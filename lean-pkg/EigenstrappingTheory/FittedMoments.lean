import EigenstrappingTheory.FittedTest
import EigenstrappingTheory.GaussianFamily

/-!
# Mean squares when the model depends on the map

Maps are vectors `y : Idx n → ℝ`, with one entry per mode. A model is an invertible matrix `U`,
which takes a map to its scaled coefficients. A surrogate in model `U` is `surr U R y = U⁻¹ R U y`.

* `dot_eq_ip` : `⟨y, z⟩ = ⟨U y, U⁻ᵀ z⟩`.
* `fitted_gap` : Theorem A1. `U` can be any function of `y`.
* `fixed_gap`, `norm_gap` : the same for a fixed model, for `⟨y, z⟩` and for `|y|²`.
* `corr_ratio` : equation (A4), for the correlation.
-/

open MeasureTheory Measure Matrix Finset ProbabilityTheory

set_option linter.unusedSectionVars false

namespace Eigenstrapping

section Model

variable {κ : Type*} {n : κ → ℕ}

/-- A list of coefficients as a vector over all modes. -/
def flat (u : Vec n) : Idx n → ℝ := fun a => u a.1 a.2

/-- A vector over all modes, split into groups. -/
def split (x : Idx n → ℝ) : Vec n := fun j i => x ⟨j, i⟩

@[simp] lemma split_flat (u : Vec n) : split (flat u) = u := rfl
@[simp] lemma flat_split (x : Idx n → ℝ) : flat (split x) = x := rfl

lemma measurable_flat : Measurable (flat (n := n)) :=
  Measurable.of_eval fun a => (measurable_pi_apply a.2).comp (measurable_pi_apply a.1)

lemma measurable_split : Measurable (split (n := n)) :=
  Measurable.of_eval fun j => Measurable.of_eval fun i => measurable_pi_apply (⟨j, i⟩ : Idx n)

lemma measurable_entry (a : Idx n) : Measurable fun u : Vec n => u a.1 a.2 :=
  (measurable_pi_apply a.2).comp (measurable_pi_apply a.1)

variable [Fintype κ]

lemma ip_split (x w : Idx n → ℝ) : ip (split x) (split w) = x ⬝ᵥ w := by
  rw [ip_eq]; rfl

variable [DecidableEq κ]

/-- The surrogate of `y` in model `U`: `U⁻¹ R U y`. -/
noncomputable def surr (U : Matrix (Idx n) (Idx n) ℝ) (R : Rotations n) (y : Idx n → ℝ) :
    Idx n → ℝ := U⁻¹ *ᵥ flat (rot R (split (U *ᵥ y)))

/-- The covariance `X` of a map in the coordinates in which `⟨y, z⟩ = ⟨U y, U⁻ᵀ z⟩`. -/
noncomputable def dualCov (U X : Matrix (Idx n) (Idx n) ℝ) : Matrix (Idx n) (Idx n) ℝ :=
  (U⁻¹)ᵀ * X * U⁻¹

/-- The part of a covariance that is not constant within groups. -/
noncomputable def het (X : Matrix (Idx n) (Idx n) ℝ) : Matrix (Idx n) (Idx n) ℝ := X - homPart X

/-- Products of two entries have a finite mean. -/
def FiniteSq (ν : Measure (Idx n → ℝ)) : Prop :=
  ∀ a b : Idx n, Integrable (fun y : Idx n → ℝ => y a * y b) ν

/-- The matrix of second moments. -/
noncomputable def momentMat (ν : Measure (Idx n → ℝ)) : Matrix (Idx n) (Idx n) ℝ :=
  Matrix.of fun a b => ∫ y, y a * y b ∂ν

variable {U : Matrix (Idx n) (Idx n) ℝ}

lemma dot_dual (x z : Idx n → ℝ) : (U⁻¹ *ᵥ x) ⬝ᵥ z = x ⬝ᵥ ((U⁻¹)ᵀ *ᵥ z) := by
  rw [dotProduct_mulVec, vecMul_transpose]

/-- The product of two maps, in scaled coefficients. -/
lemma dot_eq_ip (hU : U.det ≠ 0) (y z : Idx n → ℝ) :
    y ⬝ᵥ z = ip (split (U *ᵥ y)) (split ((U⁻¹)ᵀ *ᵥ z)) := by
  rw [ip_split, ← dot_dual, mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hU),
    one_mulVec]

lemma surr_dot (R : Rotations n) (y z : Idx n → ℝ) :
    surr U R y ⬝ᵥ z = ip (rot R (split (U *ᵥ y))) (split ((U⁻¹)ᵀ *ᵥ z)) := by
  rw [surr, dot_dual, ← ip_split, split_flat]

lemma surr_norm (R : Rotations n) (y : Idx n → ℝ) :
    surr U R y ⬝ᵥ surr U R y
      = flat (rot R (split (U *ᵥ y))) ⬝ᵥ (dualCov U 1 *ᵥ flat (rot R (split (U *ᵥ y)))) := by
  rw [surr, dot_dual, dualCov, Matrix.mul_one, mulVec_mulVec]

lemma FiniteSq.map {ν : Measure (Idx n → ℝ)} (h : FiniteSq ν) (F : Matrix (Idx n) (Idx n) ℝ) :
    FiniteSecond (ν.map fun y => split (F *ᵥ y)) := by
  intro a b
  have hm : Measurable fun y : Idx n → ℝ => split (F *ᵥ y) :=
    measurable_split.comp (measurable_mulVecLin F)
  have hg : Measurable fun u : Vec n => u a.1 a.2 * u b.1 b.2 :=
    (measurable_entry a).mul (measurable_entry b)
  rw [integrable_map_measure hg.aestronglyMeasurable hm.aemeasurable]
  have e : ((fun u : Vec n => u a.1 a.2 * u b.1 b.2) ∘ fun y : Idx n → ℝ => split (F *ᵥ y))
      = fun y => ∑ c, ∑ d, F a c * F b d * (y c * y d) := by
    funext y
    change (F *ᵥ y) a * (F *ᵥ y) b = _
    simp only [mulVec, dotProduct]
    rw [sum_mul_sum]
    exact sum_congr rfl fun c _ => sum_congr rfl fun d _ => by ring
  rw [e]
  exact integrable_finsetSum _ fun c _ => integrable_finsetSum _ fun d _ => (h c d).const_mul _

lemma secondMoment_map {ν : Measure (Idx n → ℝ)} (h : FiniteSq ν)
    (F : Matrix (Idx n) (Idx n) ℝ) :
    secondMoment (ν.map fun y => split (F *ᵥ y)) = F * momentMat ν * Fᵀ := by
  have hm : Measurable fun y : Idx n → ℝ => split (F *ᵥ y) :=
    measurable_split.comp (measurable_mulVecLin F)
  ext a b
  have hg : Measurable fun u : Vec n => u a.1 a.2 * u b.1 b.2 :=
    (measurable_entry a).mul (measurable_entry b)
  simp only [secondMoment, Matrix.of_apply]
  rw [integral_map hm.aemeasurable hg.aestronglyMeasurable]
  have e : ∀ y : Idx n → ℝ, split (F *ᵥ y) a.1 a.2 * split (F *ᵥ y) b.1 b.2
      = ∑ c, ∑ d, F a c * F b d * (y c * y d) := by
    intro y
    change (F *ᵥ y) a * (F *ᵥ y) b = _
    simp only [mulVec, dotProduct]
    rw [sum_mul_sum]
    exact sum_congr rfl fun c _ => sum_congr rfl fun d _ => by ring
  simp only [e]
  have r : (F * momentMat ν * Fᵀ) a b = ∑ c, ∑ d, F a c * F b d * momentMat ν c d := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, sum_mul]
    exact sum_comm.trans (sum_congr rfl fun c _ => sum_congr rfl fun d _ => by ring)
  rw [integral_finsetSum _ fun c _ => integrable_finsetSum _ fun d _ => (h c d).const_mul _, r]
  refine sum_congr rfl fun c _ => ?_
  rw [integral_finsetSum _ fun d _ => (h c d).const_mul _]
  exact sum_congr rfl fun d _ => integral_const_mul _ _

section Fixed

variable {P Q : Measure (Idx n → ℝ)} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

lemma push_prod (F G : Matrix (Idx n) (Idx n) ℝ) {f : Vec n × Vec n → ℝ} (hf : Measurable f) :
    ∫ p, f p ∂((P.map fun y => split (F *ᵥ y)).prod (Q.map fun z => split (G *ᵥ z)))
      = ∫ p, f (split (F *ᵥ p.1), split (G *ᵥ p.2)) ∂(P.prod Q) := by
  have h1 : Measurable fun y : Idx n → ℝ => split (F *ᵥ y) :=
    measurable_split.comp (measurable_mulVecLin F)
  have h2 : Measurable fun z : Idx n → ℝ => split (G *ᵥ z) :=
    measurable_split.comp (measurable_mulVecLin G)
  rw [Measure.map_prod_map _ _ h1 h2, integral_map (h1.prodMap h2).aemeasurable
    hf.aestronglyMeasurable]
  rfl

lemma measurable_null : Measurable fun p : Vec n × Vec n =>
    ∫ R, ip (rot R p.1) p.2 ^ 2 ∂(rotLaw n) := by
  simp only [null_variance, dotProduct]
  have h (f : Vec n × Vec n → Vec n) (hf : Measurable f) (j : κ) (i : Fin (n j)) :
      Measurable fun p => f p j i := (measurable_entry ⟨j, i⟩).comp hf
  exact Finset.measurable_fun_sum _ fun j _ => Measurable.div_const
    ((Finset.measurable_fun_sum _ fun i _ => (h _ measurable_fst j i).mul (h _ measurable_fst j i)).mul
      (Finset.measurable_fun_sum _ fun i _ => (h _ measurable_snd j i).mul
        (h _ measurable_snd j i))) _

lemma measurable_push (F : Matrix (Idx n) (Idx n) ℝ) :
    Measurable fun y : Idx n → ℝ => split (F *ᵥ y) :=
  measurable_split.comp (measurable_mulVecLin F)

lemma measurable_surr_sq (U : Matrix (Idx n) (Idx n) ℝ) :
    Measurable fun p : (Idx n → ℝ) × (Idx n → ℝ) =>
      ∫ R, (surr U R p.1 ⬝ᵥ p.2) ^ 2 ∂(rotLaw n) := by
  have h : Measurable fun p : (Idx n → ℝ) × (Idx n → ℝ) =>
      (split (U *ᵥ p.1), split ((U⁻¹)ᵀ *ᵥ p.2)) :=
    ((measurable_push U).comp measurable_fst).prodMk
      ((measurable_push (U⁻¹)ᵀ).comp measurable_snd)
  have e := measurable_null.comp h
  simp only [surr_dot]
  exact e

/-- The mean square of `⟨y, z⟩`, in any model. -/
lemma observed_form (hU : U.det ≠ 0) (hP : FiniteSq P) (hQ : FiniteSq Q) :
    ∫ p, (p.1 ⬝ᵥ p.2) ^ 2 ∂(P.prod Q)
      = frob (U * momentMat P * Uᵀ) (dualCov U (momentMat Q)) := by
  have h := observed_variance (hP.map U) (hQ.map (U⁻¹)ᵀ)
  rw [push_prod _ _ (measurable_ip.pow_const 2), secondMoment_map hP, secondMoment_map hQ,
    transpose_transpose] at h
  rw [dualCov, ← h]
  simp only [← dot_eq_ip hU]

/-- The mean square of `⟨y', z⟩` for surrogates from the fixed model `U`. -/
lemma surrogate_form (hP : FiniteSq P) (hQ : FiniteSq Q) :
    ∫ p, ∫ R, (surr U R p.1 ⬝ᵥ p.2) ^ 2 ∂(rotLaw n) ∂(P.prod Q)
      = frob (homPart (U * momentMat P * Uᵀ)) (homPart (dualCov U (momentMat Q))) := by
  have h := surrogate_variance (hP.map U) (hQ.map (U⁻¹)ᵀ)
  rw [push_prod _ _ measurable_null, secondMoment_map hP, secondMoment_map hQ,
    transpose_transpose] at h
  rw [frob_homPart, dualCov]
  simp only [groupTrace_homPart, surr_dot]
  exact h

lemma frob_parts (A B : Matrix (Idx n) (Idx n) ℝ) :
    frob A B = frob (homPart A) (homPart B) + frob (het A) (het B) := by
  have h := frob_gap A B
  rw [frob_homPart]
  simp only [groupTrace_homPart]
  rw [het, het, ← h]; ring

/-- Theorem 3 for a fixed model `U`, in map coordinates. -/
theorem fixed_gap (hU : U.det ≠ 0) (hP : FiniteSq P) (hQ : FiniteSq Q) :
    ∫ p, (p.1 ⬝ᵥ p.2) ^ 2 ∂(P.prod Q)
        - ∫ p, ∫ R, (surr U R p.1 ⬝ᵥ p.2) ^ 2 ∂(rotLaw n) ∂(P.prod Q)
      = frob (het (U * momentMat P * Uᵀ)) (het (dualCov U (momentMat Q))) := by
  rw [observed_form hU hP hQ, surrogate_form hP hQ, frob_parts]; ring

end Fixed

/-! ### Theorem A1 -/

/-- The second moments of one vector, `u uᵀ`. -/
def outer (u : Idx n → ℝ) : Matrix (Idx n) (Idx n) ℝ := vecMulVec u u

lemma momentMat_dirac (y : Idx n → ℝ) : momentMat (Measure.dirac y) = outer y := by
  ext a b; simp [momentMat, outer, vecMulVec_apply]

lemma finiteSq_dirac (y : Idx n → ℝ) : FiniteSq (Measure.dirac y) := fun a b =>
  (integrable_const (y a * y b)).congr (by
    rw [Filter.EventuallyEq, ae_dirac_eq]; simp)

lemma outer_mulVec (U : Matrix (Idx n) (Idx n) ℝ) (y : Idx n → ℝ) :
    U * outer y * Uᵀ = outer (U *ᵥ y) := by
  rw [outer, outer, mul_vecMulVec, vecMulVec_mul, vecMul_transpose]

variable {P Q : Measure (Idx n → ℝ)} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

/-- Theorem A1 for one map `y`, whose fitted model is `U`. -/
theorem gap_given_map (hU : U.det ≠ 0) (hQ : FiniteSq Q) (y : Idx n → ℝ) :
    ∫ z, (y ⬝ᵥ z) ^ 2 ∂Q - ∫ z, ∫ R, (surr U R y ⬝ᵥ z) ^ 2 ∂(rotLaw n) ∂Q
      = frob (het (outer (U *ᵥ y))) (het (dualCov U (momentMat Q))) := by
  have h := fixed_gap hU (finiteSq_dirac y) hQ
  have hp : Measurable fun z : Idx n → ℝ => (y, z) := measurable_const.prodMk measurable_id
  have h1 : Measurable fun p : (Idx n → ℝ) × (Idx n → ℝ) => (p.1 ⬝ᵥ p.2) ^ 2 := by
    unfold dotProduct; fun_prop
  have h2 := measurable_surr_sq U
  rw [Measure.dirac_prod, integral_map hp.aemeasurable h1.aestronglyMeasurable,
    integral_map hp.aemeasurable h2.aestronglyMeasurable, momentMat_dirac, outer_mulVec] at h
  exact h

lemma integrable_observed (hP : FiniteSq P) (hQ : FiniteSq Q) :
    Integrable (fun y => ∫ z, (y ⬝ᵥ z) ^ 2 ∂Q) P := by
  have e : ∀ y : Idx n → ℝ, ∫ z, (y ⬝ᵥ z) ^ 2 ∂Q
      = ∑ a, ∑ b, momentMat Q a b * (y a * y b) := by
    intro y
    have h : ∀ z : Idx n → ℝ, (y ⬝ᵥ z) ^ 2 = ∑ a, ∑ b, y a * y b * (z a * z b) := by
      intro z
      rw [sq, dotProduct, sum_mul_sum]
      exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
    simp only [h]
    rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => (hQ a b).const_mul _]
    refine sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum _ fun b _ => (hQ a b).const_mul _]
    exact sum_congr rfl fun b _ => by rw [integral_const_mul, mul_comm]; rfl
  simp only [e]
  exact integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => (hP a b).const_mul _

/-- **Theorem A1.** The model `U y` is any function of the map `y` that is randomised, and `z` is
independent of `y`. The mean square of `⟨y, z⟩` exceeds that of the surrogates by the mean of
`⟨(û ûᵀ)^⊥, B̂^⊥⟩`, where `û = U(y) y` and `B̂ = U(y)⁻ᵀ B U(y)⁻¹`. The only condition is that the
surrogates have a finite mean square. -/
theorem fitted_gap (U : (Idx n → ℝ) → Matrix (Idx n) (Idx n) ℝ) (hU : ∀ y, (U y).det ≠ 0)
    (hP : FiniteSq P) (hQ : FiniteSq Q)
    (hfin : Integrable (fun y => ∫ z, ∫ R, (surr (U y) R y ⬝ᵥ z) ^ 2 ∂(rotLaw n) ∂Q) P) :
    ∫ y, ∫ z, (y ⬝ᵥ z) ^ 2 ∂Q ∂P
        - ∫ y, ∫ z, ∫ R, (surr (U y) R y ⬝ᵥ z) ^ 2 ∂(rotLaw n) ∂Q ∂P
      = ∫ y, frob (het (outer (U y *ᵥ y))) (het (dualCov (U y) (momentMat Q))) ∂P := by
  rw [← integral_sub (integrable_observed hP hQ) hfin]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y => gap_given_map (hU y) hQ y)

/-! ### The correlation, for a fixed model -/

lemma momentMat_basis_sum : ∑ k : Idx n, outer (Pi.single k (1 : ℝ)) = 1 := by
  ext a b
  rw [Matrix.sum_apply, Matrix.one_apply]
  simp [outer, vecMulVec_apply, Pi.single_apply]

lemma homPart_sum {ι : Type*} (s : Finset ι) (X : ι → Matrix (Idx n) (Idx n) ℝ) :
    homPart (∑ k ∈ s, X k) = ∑ k ∈ s, homPart (X k) := by
  ext a b
  rw [Matrix.sum_apply]
  by_cases h : a = b
  · subst h
    simp only [homPart, diagonal_apply_eq, groupTrace, Matrix.sum_apply]
    rw [← sum_div]
    exact congrArg (· / (n a.1 : ℝ)) sum_comm
  · simp [homPart, h]

lemma dualCov_sum {ι : Type*} (s : Finset ι) (X : ι → Matrix (Idx n) (Idx n) ℝ) :
    dualCov U (∑ k ∈ s, X k) = ∑ k ∈ s, dualCov U (X k) := by
  simp only [dualCov, Matrix.mul_sum, Matrix.sum_mul]

lemma frob_sum_right {ι : Type*} (s : Finset ι) (A : Matrix (Idx n) (Idx n) ℝ)
    (X : ι → Matrix (Idx n) (Idx n) ℝ) : frob A (∑ k ∈ s, X k) = ∑ k ∈ s, frob A (X k) := by
  simp only [frob, Matrix.sum_apply, mul_sum]
  exact (sum_congr rfl fun a _ => sum_comm).trans sum_comm

lemma prod_dirac_integral (x : Idx n → ℝ) {f : (Idx n → ℝ) × (Idx n → ℝ) → ℝ}
    (hf : Measurable f) : ∫ p, f p ∂(P.prod (Measure.dirac x)) = ∫ y, f (y, x) ∂P := by
  have h : Measurable fun y : Idx n → ℝ => (y, x) := measurable_id.prodMk measurable_const
  rw [Measure.prod_dirac, integral_map h.aemeasurable hf.aestronglyMeasurable]

lemma dot_self_basis (x : Idx n → ℝ) : x ⬝ᵥ x = ∑ k, (x ⬝ᵥ Pi.single k 1) ^ 2 := by
  simp only [dotProduct_single, mul_one, sq]
  rfl

/-- The mean squared norm of a map, in any model. `Q = U⁻ᵀ U⁻¹` takes the place of the covariance
of a second map. -/
lemma norm_form (hU : U.det ≠ 0) (hP : FiniteSq P) :
    ∫ y, y ⬝ᵥ y ∂P = frob (U * momentMat P * Uᵀ) (dualCov U 1) := by
  have hm : Measurable fun p : (Idx n → ℝ) × (Idx n → ℝ) => (p.1 ⬝ᵥ p.2) ^ 2 := by
    unfold dotProduct; fun_prop
  have hk : ∀ k : Idx n, ∫ y, (y ⬝ᵥ Pi.single k 1) ^ 2 ∂P
      = frob (U * momentMat P * Uᵀ) (dualCov U (outer (Pi.single k 1))) := by
    intro k
    rw [← momentMat_dirac, ← observed_form hU hP (finiteSq_dirac _), prod_dirac_integral _ hm]
  have hi : ∀ k ∈ (univ : Finset (Idx n)),
      Integrable (fun y : Idx n → ℝ => (y ⬝ᵥ Pi.single k 1) ^ 2) P := fun k _ =>
    (hP k k).congr (Filter.Eventually.of_forall fun y => by simp [sq])
  simp only [dot_self_basis]
  rw [integral_finsetSum _ hi]
  simp only [hk]
  rw [← frob_sum_right, ← dualCov_sum, momentMat_basis_sum]

/-- The mean squared norm of the surrogates from the fixed model `U`. -/
lemma surr_norm_form (hP : FiniteSq P) :
    ∫ y, ∫ R, surr U R y ⬝ᵥ surr U R y ∂(rotLaw n) ∂P
      = frob (homPart (U * momentMat P * Uᵀ)) (homPart (dualCov U 1)) := by
  have hk : ∀ k : Idx n, ∫ y, ∫ R, (surr U R y ⬝ᵥ Pi.single k 1) ^ 2 ∂(rotLaw n) ∂P
      = frob (homPart (U * momentMat P * Uᵀ)) (homPart (dualCov U (outer (Pi.single k 1)))) := by
    intro k
    rw [← momentMat_dirac, ← surrogate_form hP (finiteSq_dirac _),
      prod_dirac_integral _ (measurable_surr_sq U)]
  have hc : ∀ (y : Idx n → ℝ) (c : Idx n),
      Continuous fun R : Rotations n => rot R (split (U *ᵥ y)) c.1 c.2 := fun y c =>
    (continuous_rot _ c.2).comp (continuous_apply c.1)
  have hR : ∀ (y : Idx n → ℝ), ∀ k ∈ (univ : Finset (Idx n)),
      Integrable (fun R : Rotations n => (surr U R y ⬝ᵥ Pi.single k 1) ^ 2) (rotLaw n) := by
    intro y k _
    simp only [surr_dot, ip_eq]
    exact Continuous.integrable_of_hasCompactSupport
      ((continuous_finsetSum _ fun c _ => (hc y c).mul continuous_const).pow 2)
      (HasCompactSupport.of_compactSpace _)
  have hi : ∀ k ∈ (univ : Finset (Idx n)), Integrable (fun y : Idx n → ℝ =>
      ∫ R, (surr U R y ⬝ᵥ Pi.single k 1) ^ 2 ∂(rotLaw n)) P := by
    intro k _
    simp only [surr_dot, null_variance]
    refine integrable_finsetSum _ fun j _ => Integrable.div_const (Integrable.mul_const ?_ _) _
    exact integrable_finsetSum _ fun i _ =>
      (hP.map U ⟨j, i⟩ ⟨j, i⟩).comp_measurable (measurable_push U)
  have e : ∀ y : Idx n → ℝ, ∫ R, surr U R y ⬝ᵥ surr U R y ∂(rotLaw n)
      = ∑ k, ∫ R, (surr U R y ⬝ᵥ Pi.single k 1) ^ 2 ∂(rotLaw n) := by
    intro y
    simp only [dot_self_basis (surr U _ y)]
    exact integral_finsetSum _ (hR y)
  simp only [e]
  rw [integral_finsetSum _ hi]
  simp only [hk]
  rw [← frob_sum_right, ← homPart_sum, ← dualCov_sum, momentMat_basis_sum]

/-- Shared heterogeneity of `A` and `X`, as a fraction of the part that the surrogates keep. -/
noncomputable def eta (A X : Matrix (Idx n) (Idx n) ℝ) : ℝ :=
  frob (het A) (het X) / frob (homPart A) (homPart X)

/-- **Equation (A4).** For the correlation, heterogeneity shared with `z` is offset by
heterogeneity shared with `Q = U⁻ᵀ U⁻¹`, which changes the norms of the surrogates. -/
theorem corr_ratio (hU : U.det ≠ 0) (hP : FiniteSq P) (hQ : FiniteSq Q)
    (hB : frob (homPart (U * momentMat P * Uᵀ)) (homPart (dualCov U (momentMat Q))) ≠ 0)
    (hQ' : frob (homPart (U * momentMat P * Uᵀ)) (homPart (dualCov U 1)) ≠ 0) :
    ((∫ p, (p.1 ⬝ᵥ p.2) ^ 2 ∂(P.prod Q)) / ∫ y, y ⬝ᵥ y ∂P)
        / ((∫ p, ∫ R, (surr U R p.1 ⬝ᵥ p.2) ^ 2 ∂(rotLaw n) ∂(P.prod Q))
          / ∫ y, ∫ R, surr U R y ⬝ᵥ surr U R y ∂(rotLaw n) ∂P)
      = (1 + eta (U * momentMat P * Uᵀ) (dualCov U (momentMat Q)))
          / (1 + eta (U * momentMat P * Uᵀ) (dualCov U 1)) := by
  rw [observed_form hU hP hQ, surrogate_form hP hQ, norm_form hU hP, surr_norm_form hP,
    frob_parts (U * momentMat P * Uᵀ) (dualCov U (momentMat Q)),
    frob_parts (U * momentMat P * Uᵀ) (dualCov U 1), eta, eta]
  have s : ∀ a b : ℝ, a ≠ 0 → 1 + b / a = (a + b) / a := fun a b h => by field_simp
  rw [s _ _ hB, s _ _ hQ']
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  ring

/-- If `z` is white, the average of `⟨x, z⟩²` over `z` is a fixed multiple of `|x|²` for every map
`x`, surrogates included, whatever model is used. -/
theorem white_ratio {σ2 : ℝ} (hQ : FiniteSq Q) (hw : momentMat Q = σ2 • 1) (x : Idx n → ℝ) :
    ∫ z, (x ⬝ᵥ z) ^ 2 ∂Q = σ2 * (x ⬝ᵥ x) := by
  have h : ∀ z : Idx n → ℝ, (x ⬝ᵥ z) ^ 2 = ∑ a, ∑ b, x a * x b * (z a * z b) := by
    intro z
    rw [sq, dotProduct, sum_mul_sum]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  have hM : ∀ a b, ∫ z, z a * z b ∂Q = σ2 * (1 : Matrix (Idx n) (Idx n) ℝ) a b := fun a b => by
    have := congrFun (congrFun hw a) b
    simpa [momentMat] using this
  simp only [h]
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => (hQ a b).const_mul _,
    dotProduct, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ fun b _ => (hQ a b).const_mul _]
  simp only [integral_const_mul, hM, Matrix.one_apply]
  simp; ring

end Model

end Eigenstrapping
