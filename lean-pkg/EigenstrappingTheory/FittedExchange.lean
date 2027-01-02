import EigenstrappingTheory.FittedMoments
import EigenstrappingTheory.Beta

/-!
# When are surrogates from a fitted model exchangeable with the map?

* `constant_on_rotations` : a quadratic form that does not change when each group is rotated is a
  multiple of the identity within each group, and has no terms between groups.
* `right_of_exchangeable` : Theorem A2. For a Gaussian map and a fit that ignores scale, the
  surrogates are exchangeable with the map only if the fitted model is right almost surely.
-/

open MeasureTheory Measure Matrix Finset ProbabilityTheory
open scoped ENNReal NNReal MatrixOrder

set_option linter.unusedSectionVars false

namespace Eigenstrapping

/-! ### A density that is shared by a map and its surrogate -/

section Density

variable {X G : Type*} [MeasurableSpace X] [MeasurableSpace G]

lemma map_withDensity_comp {Y : Type*} [MeasurableSpace Y] (μ : Measure X) {g : X → Y}
    (hg : Measurable g) {f : Y → ℝ≥0∞} (hf : Measurable f) :
    (μ.withDensity (f ∘ g)).map g = (μ.map g).withDensity f := by
  ext s hs
  rw [map_apply hg hs, withDensity_apply _ (hg hs), withDensity_apply _ hs,
    setLIntegral_map hs hf hg]
  rfl

/-- If a map and its surrogate can be exchanged, and still can after a change of scale, then the
density ratio of the two scales is the same at the map and at the surrogate. -/
lemma ratio_shared (P : Measure X) [IsProbabilityMeasure P] (μ : Measure G)
    [IsProbabilityMeasure μ] {F : X → G → X} (hF : Measurable fun p : X × G => F p.1 p.2)
    {s : X → X} (hs : Measurable s) (hFs : ∀ x g, F (s x) g = s (F x g))
    (hsym : ((P.prod μ).map fun p => (p.1, F p.1 p.2)).map Prod.swap
      = (P.prod μ).map fun p => (p.1, F p.1 p.2))
    {ρ : X → ℝ≥0∞} (hρ : Measurable ρ) {c : ℝ≥0∞} (hP : P.withDensity ρ = c • P.map s) :
    ∀ᵐ p ∂(P.prod μ), ρ p.1 = ρ (F p.1 p.2) := by
  set Φ : X × G → X × X := fun p => (p.1, F p.1 p.2)
  have hΦ : Measurable Φ := measurable_fst.prodMk hF
  set m := (P.prod μ).map Φ
  have : IsProbabilityMeasure m := by infer_instance
  have hss : Measurable (Prod.map s s) := hs.prodMap hs
  have h1 : m.withDensity (ρ ∘ Prod.fst) = c • m.map (Prod.map s s) := by
    have a : m.withDensity (ρ ∘ Prod.fst) = ((P.withDensity ρ).prod μ).map Φ := by
      rw [prod_withDensity_left hρ, ← map_withDensity_comp _ hΦ (hρ.comp measurable_fst)]
      rfl
    have b : ((P.map s).prod μ) = (P.prod μ).map (Prod.map s id) := by
      have := Measure.map_prod_map P μ hs measurable_id
      rwa [Measure.map_id] at this
    have : SFinite (P.map s) := inferInstance
    rw [a, hP, Measure.prod_smul_left, Measure.map_smul _ hΦ.aemeasurable, b, map_map hΦ (hs.prodMap measurable_id),
      map_map hss hΦ]
    congr 2
    funext p
    simp [Φ, hFs]
  have h2 : (m.withDensity (ρ ∘ Prod.fst)).map Prod.swap = m.withDensity (ρ ∘ Prod.fst) := by
    rw [h1, Measure.map_smul _ measurable_swap.aemeasurable, map_map measurable_swap hss]
    have : (Prod.swap ∘ Prod.map s s : X × X → X × X) = Prod.map s s ∘ Prod.swap := rfl
    rw [this, ← map_map hss measurable_swap, hsym]
  have h3 : (m.withDensity (ρ ∘ Prod.fst)).map Prod.swap = m.withDensity (ρ ∘ Prod.snd) := by
    have := map_withDensity_comp m (measurable_swap (α := X) (β := X))
      (f := ρ ∘ Prod.snd) (hρ.comp measurable_snd)
    rw [hsym] at this
    exact this
  have h4 := (withDensity_eq_iff_of_sigmaFinite (μ := m) (hρ.comp measurable_fst).aemeasurable
    (hρ.comp measurable_snd).aemeasurable).mp (h2.symm.trans h3)
  exact ae_of_ae_map hΦ.aemeasurable h4

/-- If a map and its `M ≥ 1` surrogates are exchangeable, so are the map and the first one. -/
lemma pair_of_collection (P : Measure X) [IsProbabilityMeasure P] (μ : Measure G)
    [IsProbabilityMeasure μ] {F : X → G → X} (hF : Measurable fun p : X × G => F p.1 p.2) {M : ℕ}
    (hM : 0 < M) (h : Exchangeable ((P.prod (Measure.pi fun _ : Fin M => μ)).map fun p =>
      (Fin.cons p.1 fun m => F p.1 (p.2 m) : Fin (M + 1) → X))) :
    ((P.prod μ).map fun p => (p.1, F p.1 p.2)).map Prod.swap
      = (P.prod μ).map fun p => (p.1, F p.1 p.2) := by
  obtain ⟨N, rfl⟩ : ∃ N, M = N + 1 := ⟨M - 1, by omega⟩
  have hmeas : Measurable fun p : X × (Fin (N + 1) → G) =>
      (Fin.cons p.1 fun m => F p.1 (p.2 m) : Fin (N + 1 + 1) → X) := by
    refine Measurable.of_eval fun i => ?_
    refine Fin.cases ?_ (fun m => ?_) i
    · simpa only [Fin.cons_zero] using measurable_fst
    · have hp : Measurable fun p : X × (Fin (N + 1) → G) => (p.1, p.2 m) :=
        measurable_fst.prodMk ((measurable_pi_apply m).comp measurable_snd)
      simp only [Fin.cons_succ]
      exact hF.comp hp
  have hg : Measurable fun s : Fin (N + 1 + 1) → X => (s 0, s 1) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  have hpair : ((P.prod (Measure.pi fun _ : Fin (N + 1) => μ)).map fun p =>
      (Fin.cons p.1 fun m => F p.1 (p.2 m) : Fin (N + 1 + 1) → X)).map (fun s => (s 0, s 1))
      = (P.prod μ).map fun p => (p.1, F p.1 p.2) := by
    have e := (MeasurePreserving.id P).prod
      (measurePreserving_eval (fun _ : Fin (N + 1) => μ) 0)
    have hP : Measurable fun p : X × G => (p.1, F p.1 p.2) := measurable_fst.prodMk hF
    rw [map_map hg hmeas, ← e.map_eq, map_map hP e.measurable]
    rfl
  rw [← hpair, map_map measurable_swap hg]
  conv_rhs => rw [← h (Equiv.swap 0 1), map_map hg (measurable_comp_perm _)]
  rfl

end Density

/-! ### Quadratic forms that are constant under rotation -/

section Form

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {n : κ → ℕ}

/-- The bilinear form of a matrix on lists of coefficients. -/
def form (X : Matrix (Idx n) (Idx n) ℝ) (v w : Vec n) : ℝ := flat v ⬝ᵥ X *ᵥ flat w

lemma flat_add (v w : Vec n) : flat (v + w) = flat v + flat w := rfl

lemma form_add_left (X : Matrix (Idx n) (Idx n) ℝ) (v v' w : Vec n) :
    form X (v + v') w = form X v w + form X v' w := by
  rw [form, flat_add, add_dotProduct]; rfl

lemma form_add_right (X : Matrix (Idx n) (Idx n) ℝ) (v w w' : Vec n) :
    form X v (w + w') = form X v w + form X v w' := by
  rw [form, flat_add, mulVec_add, dotProduct_add]; rfl

lemma form_smul_left (X : Matrix (Idx n) (Idx n) ℝ) (a : ℝ) (v w : Vec n) :
    form X (a • v) w = a * form X v w := by
  rw [form, show flat (a • v) = a • flat v from rfl, smul_dotProduct]; rfl

lemma form_smul_right (X : Matrix (Idx n) (Idx n) ℝ) (a : ℝ) (v w : Vec n) :
    form X v (a • w) = a * form X v w := by
  rw [form, show flat (a • w) = a • flat w from rfl, mulVec_smul, dotProduct_smul]; rfl

lemma form_comm {X : Matrix (Idx n) (Idx n) ℝ} (hX : Xᵀ = X) (v w : Vec n) :
    form X v w = form X w v := by
  rw [form, form, dotProduct_comm, ← vecMul_transpose, hX, dotProduct_mulVec]

/-- The list with one coefficient equal to one. -/
def unit (a : Idx n) : Vec n := split (Pi.single a 1)

lemma form_unit (X : Matrix (Idx n) (Idx n) ℝ) (a b : Idx n) :
    form X (unit a) (unit b) = X a b := by
  simp [form, unit]

/-- Two vectors of equal length differ by a rotation. -/
lemma exists_rot_of_norm {m : ℕ} {x y : Fin m → ℝ} (h : x ⬝ᵥ x = y ⬝ᵥ y) (hx : x ≠ 0) :
    ∃ Q : groupRot m, mat Q.1 *ᵥ x = y := by
  have hpos : 0 < x ⬝ᵥ x := lt_of_le_of_ne (dot_self_nonneg x) fun h0 =>
    hx (dotProduct_self_eq_zero.mp h0.symm)
  obtain ⟨i, -⟩ : ∃ i, x i ≠ 0 := by
    by_contra hc; push Not at hc; exact hx (funext hc)
  set r := Real.sqrt (x ⬝ᵥ x)
  have hr : 0 < r := Real.sqrt_pos.mpr hpos
  have hr2 : r * r = x ⬝ᵥ x := Real.mul_self_sqrt hpos.le
  have hu : ∀ v : Fin m → ℝ, v ⬝ᵥ v = x ⬝ᵥ x → (r⁻¹ • v) ⬝ᵥ (r⁻¹ • v) = 1 := by
    intro v hv
    rw [smul_dotProduct, dotProduct_smul, hv, ← hr2]
    simp only [smul_eq_mul]; field_simp
  obtain ⟨S, hS⟩ := exists_rot i _ (hu x rfl)
  obtain ⟨T, hT⟩ := exists_rot i _ (hu y h.symm)
  refine ⟨T * S⁻¹, ?_⟩
  have e1 : mat S⁻¹.1 *ᵥ (r⁻¹ • x) = Pi.single i 1 := by
    rw [← hS, ← mat_mul_mulVec, inv_mul_cancel]
    change (1 : Matrix (Fin m) (Fin m) ℝ) *ᵥ _ = _
    rw [one_mulVec]
  have e2 : mat (T * S⁻¹).1 *ᵥ (r⁻¹ • x) = r⁻¹ • y := by
    rw [mat_mul_mulVec, e1, hT]
  rw [mulVec_smul] at e2
  exact smul_right_injective _ (inv_ne_zero hr.ne') e2

lemma exists_rot_vec {u v : Vec n} (h : ∀ j, u j ⬝ᵥ u j = v j ⬝ᵥ v j) (hu : ∀ j, n j ≠ 0 → u j ≠ 0) :
    ∃ R : Rotations n, rot R u = v := by
  have : ∀ j, ∃ Q : groupRot (n j), mat Q.1 *ᵥ u j = v j := by
    intro j
    by_cases hj : n j = 0
    · have : IsEmpty (Fin (n j)) := by rw [hj]; infer_instance
      exact ⟨1, Subsingleton.elim _ _⟩
    · exact exists_rot_of_norm (h j) (hu j hj)
  choose R hR using this
  exact ⟨R, funext hR⟩

/-- A quadratic form that keeps the same value under every rotation of the groups is a multiple of
the identity within each group, with no terms between groups. Every group must have some power. -/
theorem constant_on_rotations {X : Matrix (Idx n) (Idx n) ℝ} (hX : Xᵀ = X) {u : Vec n}
    (hu : ∀ j, n j ≠ 0 → u j ≠ 0) {c : ℝ} (h : ∀ R : Rotations n, form X (rot R u) (rot R u) = c) :
    X = homPart X := by
  set N : κ → ℝ := fun j => u j ⬝ᵥ u j
  have hN : ∀ j, n j ≠ 0 → 0 < N j := fun j hj =>
    lt_of_le_of_ne (dot_self_nonneg _) fun h0 => hu j hj (dotProduct_self_eq_zero.mp h0.symm)
  have H : ∀ w : Vec n, (∀ j, w j ⬝ᵥ w j = N j) → form X w w = c := by
    intro w hw
    obtain ⟨R, hR⟩ := exists_rot_vec (fun j => (hw j).symm) hu
    rw [← hR]; exact h R
  have key : ∀ (w : Vec n), (∀ j, w j ⬝ᵥ w j = N j) → ∀ (j : κ) (v : Fin (n j) → ℝ), v ⬝ᵥ v = N j →
      form X (Pi.single j v) (Function.update w j 0) = 0
        ∧ form X (Pi.single j v) (Pi.single j v)
          = c - form X (Function.update w j 0) (Function.update w j 0) := by
    intro w hw j v hv
    have hn : ∀ v' : Fin (n j) → ℝ, v' ⬝ᵥ v' = N j →
        form X (Pi.single j v') (Pi.single j v')
          + 2 * form X (Pi.single j v') (Function.update w j 0)
          + form X (Function.update w j 0) (Function.update w j 0) = c := by
      intro v' hv'
      have h1 := H (Pi.single j v' + Function.update w j 0) (by
        intro k
        by_cases hk : k = j
        · subst hk; simpa using hv'
        · simpa [hk] using hw k)
      rw [form_add_left, form_add_right, form_add_right,
        form_comm hX (Function.update w j 0) (Pi.single j v')] at h1
      linarith
    have h1 := hn v hv
    have h2 := hn (-v) (by simpa using hv)
    have e : (Pi.single j (-v) : Vec n) = (-1 : ℝ) • Pi.single j v := by
      rw [neg_one_smul, Pi.single_neg]
    rw [e, form_smul_left, form_smul_left, form_smul_right] at h2
    exact ⟨by linarith, by linarith⟩
  have hunit : ∀ a : Idx n, unit a = Pi.single a.1 (Pi.single a.2 1) := by
    rintro ⟨j, i⟩
    funext k l
    by_cases hk : k = j
    · subst hk
      by_cases hl : l = i
      · subst hl; simp [unit, split]
      · simp [unit, split, hl]
    · simp [unit, split, hk]
  have hdot : ∀ {m : ℕ} (i : Fin m) (t : ℝ), 0 ≤ t →
      (Real.sqrt t • Pi.single i (1 : ℝ) : Fin m → ℝ) ⬝ᵥ (Real.sqrt t • Pi.single i 1) = t := by
    intro m i t ht
    rw [smul_dotProduct, dotProduct_smul]; simp [Real.mul_self_sqrt ht]
  have hsingle : ∀ (a : Idx n) (t : ℝ),
      (Pi.single a.1 (t • Pi.single a.2 1) : Vec n) = t • unit a := by
    intro a t
    rw [hunit]
    exact Pi.single_smul _ _ _
  have hdiag : ∀ a : Idx n, N a.1 * X a a
      = c - form X (Function.update u a.1 0) (Function.update u a.1 0) := by
    intro a
    have ht := (hN a.1 (by have := a.2.pos; omega)).le
    have h1 := (key u (fun _ => rfl) a.1 _ (hdot a.2 _ ht)).2
    rw [hsingle, form_smul_left, form_smul_right, form_unit, ← mul_assoc,
      Real.mul_self_sqrt ht] at h1
    exact h1
  have hsame : ∀ (j : κ) (i l : Fin (n j)), X ⟨j, i⟩ ⟨j, i⟩ = X ⟨j, l⟩ ⟨j, l⟩ := by
    intro j i l
    have h1 := (hdiag ⟨j, i⟩).trans (hdiag ⟨j, l⟩).symm
    exact mul_left_cancel₀ (hN j (by have := i.pos; omega)).ne' h1
  have hoff : ∀ a b : Idx n, a ≠ b → X a b = 0 := by
    rintro ⟨j, i⟩ ⟨k, l⟩ hab
    have hj := hN j (by have := i.pos; omega)
    have hk := hN k (by have := l.pos; omega)
    by_cases hjk : j = k
    · subst hjk
      have hil : i ≠ l := fun e => hab (by rw [e])
      have ht : 0 ≤ N j / 2 := by positivity
      have h1 := (key u (fun _ => rfl) j (Real.sqrt (N j / 2) • (Pi.single i 1 + Pi.single l 1)) (by
        rw [smul_dotProduct, dotProduct_smul, smul_smul, Real.mul_self_sqrt ht]
        simp [hil, hil.symm]; ring)).2
      have e : (Pi.single j (Real.sqrt (N j / 2) • (Pi.single i 1 + Pi.single l 1)) : Vec n)
          = Real.sqrt (N j / 2) • (unit ⟨j, i⟩ + unit ⟨j, l⟩) := by
        rw [hunit, hunit, ← Pi.single_add]
        exact Pi.single_smul _ _ _
      rw [e, form_smul_left, form_smul_right, ← mul_assoc, Real.mul_self_sqrt ht, form_add_left,
        form_add_right, form_add_right, form_unit, form_unit, form_unit, form_unit,
        ← hdiag ⟨j, i⟩, hsame j l i,
        show X ⟨j, l⟩ ⟨j, i⟩ = X ⟨j, i⟩ ⟨j, l⟩ from congrFun (congrFun hX ⟨j, i⟩) ⟨j, l⟩] at h1
      have h2 : N j * X ⟨j, i⟩ ⟨j, l⟩ = 0 := by linarith
      exact (mul_eq_zero.mp h2).resolve_left hj.ne'
    · have hs : ∀ ε : ℝ, ε * ε = 1 →
          Real.sqrt (N j) * (ε * Real.sqrt (N k) * X ⟨j, i⟩ ⟨k, l⟩
            + form X (unit ⟨j, i⟩) (Function.update (Function.update u k 0) j 0)) = 0 := by
        intro ε hε
        have hv : ((ε * Real.sqrt (N k)) • Pi.single l 1 : Fin (n k) → ℝ)
            ⬝ᵥ ((ε * Real.sqrt (N k)) • Pi.single l 1) = N k := by
          rw [smul_dotProduct, dotProduct_smul, smul_smul,
            show ε * √(N k) * (ε * √(N k)) = (ε * ε) * (√(N k) * √(N k)) by ring, hε,
            Real.mul_self_sqrt hk.le]
          simp
        have h1 := (key (Function.update u k ((ε * Real.sqrt (N k)) • Pi.single l 1)) (by
          intro q
          by_cases hq : q = k
          · subst hq; rw [Function.update_self]; exact hv
          · rw [Function.update_of_ne hq]) j _ (hdot i _ hj.le)).1
        have e : Function.update (Function.update u k ((ε * Real.sqrt (N k)) • Pi.single l 1)) j 0
            = (ε * Real.sqrt (N k)) • unit ⟨k, l⟩
              + Function.update (Function.update u k 0) j 0 := by
          rw [← hsingle ⟨k, l⟩]
          funext q
          by_cases hq : q = j
          · subst hq; simp [hjk]
          · by_cases hq' : q = k
            · subst hq'; simp [hq]
            · simp [hq, hq']
        rw [hsingle ⟨j, i⟩, form_smul_left, e, form_add_right, form_smul_right, form_unit] at h1
        exact h1
      have h1 := hs 1 (by norm_num)
      have h2 := hs (-1) (by norm_num)
      have h3 : Real.sqrt (N j) * Real.sqrt (N k) * X ⟨j, i⟩ ⟨k, l⟩ = 0 := by linarith
      exact (mul_eq_zero.mp h3).resolve_left
        (mul_pos (Real.sqrt_pos.mpr hj) (Real.sqrt_pos.mpr hk)).ne'
  ext a b
  by_cases hab : a = b
  · subst hab
    obtain ⟨j, i⟩ := a
    have hn : (n j : ℝ) ≠ 0 := by have := i.pos; exact_mod_cast (by omega : n j ≠ 0)
    rw [homPart, diagonal_apply_eq, groupTrace, sum_congr rfl fun l _ => (hsame j i l).symm]
    simp [hn]
  · rw [hoff a b hab, homPart, diagonal_apply_ne _ hab]

/-! ### Theorem A2 -/

lemma gaussCov_scale {A : Matrix (Idx n) (Idx n) ℝ} (hA : A.PosDef) {k : ℝ} (hk : 0 < k) :
    (gaussCov A).map (fun y => k • y) = gaussCov (k ^ 2 • A) := by
  have h0 : 0 ≤ A := Matrix.nonneg_iff_posSemidef.mpr hA.posSemidef
  have hs : CFC.sqrt (k ^ 2 • A) = k • CFC.sqrt A := by
    refine CFC.sqrt_unique ?_ (smul_nonneg hk.le (CFC.sqrt_nonneg A))
    rw [smul_mul_smul_comm, CFC.sqrt_mul_sqrt_self A h0, sq]
  rw [gaussCov, gaussCov, hs, Measure.map_map (by fun_prop) (measurable_mulVecLin _)]
  congr 1
  funext w
  simp

/-- The model `U` is right for the covariance `A`: the scaled coefficients have equal variances and
no correlations within each group, and no correlations between groups. -/
def Right (U A : Matrix (Idx n) (Idx n) ℝ) : Prop := U * A * Uᵀ = homPart (U * A * Uᵀ)

lemma right_of_dual {U A : Matrix (Idx n) (Idx n) ℝ} (hA : A.PosDef) (hU : U.det ≠ 0)
    (h : dualCov U A⁻¹ = homPart (dualCov U A⁻¹)) : Right U A := by
  have hA1 := mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA.det_pos.ne')
  have hU1 := mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hU)
  have hU2 := nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hU)
  have h1 : U * A * Uᵀ * dualCov U A⁻¹ = 1 := by
    have e : Uᵀ * (U⁻¹)ᵀ = 1 := by rw [← transpose_mul, hU2, transpose_one]
    calc U * A * Uᵀ * dualCov U A⁻¹ = U * A * (Uᵀ * (U⁻¹)ᵀ) * A⁻¹ * U⁻¹ := by
          simp only [dualCov, Matrix.mul_assoc]
      _ = 1 := by rw [e, Matrix.mul_one, Matrix.mul_assoc U, hA1, Matrix.mul_one, hU1]
  set d : Idx n → ℝ := fun a => groupTrace (dualCov U A⁻¹) a.1 / n a.1
  have h2 : dualCov U A⁻¹ = diagonal d := h
  rw [h2] at h1
  have hd : ∀ a b, (U * A * Uᵀ) a b * d b = if a = b then 1 else 0 := by
    intro a b
    rw [← mul_diagonal, h1]
    exact Matrix.one_apply
  have hd0 : ∀ a, d a ≠ 0 := fun a h0 => by simpa [h0] using hd a a
  have h3 : U * A * Uᵀ = diagonal fun a => (d a)⁻¹ := by
    ext a b
    by_cases hab : a = b
    · subst hab
      rw [diagonal_apply_eq]
      exact eq_inv_of_mul_eq_one_left (by simpa using hd a a)
    · rw [diagonal_apply_ne _ hab]
      exact (mul_eq_zero.mp (by simpa [hab] using hd a b)).resolve_right (hd0 b)
  rw [Right, h3]
  ext a b
  by_cases hab : a = b
  · subst hab
    have hn : (n a.1 : ℝ) ≠ 0 := by have := a.2.pos; exact_mod_cast (by omega : n a.1 ≠ 0)
    have e : ∀ i : Fin (n a.1), diagonal (fun a => (d a)⁻¹) ⟨a.1, i⟩ ⟨a.1, i⟩ = (d a)⁻¹ :=
      fun i => diagonal_apply_eq _ _
    rw [homPart, diagonal_apply_eq, diagonal_apply_eq, groupTrace, sum_congr rfl fun i _ => e i,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_cancel_left₀ _ hn]
  · rw [homPart, diagonal_apply_ne _ hab, diagonal_apply_ne _ hab]

lemma measurable_surr {U : (Idx n → ℝ) → Matrix (Idx n) (Idx n) ℝ} (hUm : Measurable U) :
    Measurable fun p : (Idx n → ℝ) × Rotations n => surr (U p.1) p.2 p.1 := by
  have hent : ∀ a b, Measurable fun y => U y a b := fun a b =>
    (measurable_pi_apply b).comp ((measurable_pi_apply a).comp hUm)
  have hinv : ∀ a b, Measurable fun y => (U y)⁻¹ a b := by
    intro a b
    have e : ∀ y, (U y)⁻¹ a b = ((U y).det)⁻¹ * (U y).adjugate a b := by
      intro y; rw [Matrix.inv_def, Ring.inverse_eq_inv']; rfl
    simp only [e]
    have h1 : Measurable fun y => (U y).det :=
      (Continuous.matrix_det continuous_id).measurable.comp hUm
    have h2 : Measurable fun y => (U y).adjugate a b :=
      ((Continuous.matrix_adjugate continuous_id).matrix_elem a b).measurable.comp hUm
    exact h1.inv.mul h2
  have h1 : Measurable fun p : (Idx n → ℝ) × Rotations n => split (U p.1 *ᵥ p.1) := by
    refine measurable_split.comp (Measurable.of_eval fun a => ?_)
    exact Finset.measurable_fun_sum _ fun b _ =>
      ((hent a b).comp measurable_fst).mul ((measurable_pi_apply b).comp measurable_fst)
  have h2 := measurable_rot_pair.comp (measurable_snd.prodMk h1)
  refine Measurable.of_eval fun a => ?_
  exact Finset.measurable_fun_sum _ fun b _ =>
    ((hinv a b).comp measurable_fst).mul ((measurable_entry b).comp h2)

/-- The joint law of a map and one surrogate, from the model `U y` fitted to the map. -/
noncomputable def fittedPair (P : Measure (Idx n → ℝ))
    (U : (Idx n → ℝ) → Matrix (Idx n) (Idx n) ℝ) : Measure ((Idx n → ℝ) × (Idx n → ℝ)) :=
  (P.prod (rotLaw n)).map fun p => (p.1, surr (U p.1) p.2 p.1)

/-- The joint law of a map and `M` surrogates, all from the model `U y` fitted to the map. -/
noncomputable def fittedJoint (P : Measure (Idx n → ℝ))
    (U : (Idx n → ℝ) → Matrix (Idx n) (Idx n) ℝ) (M : ℕ) : Measure (Fin (M + 1) → Idx n → ℝ) :=
  (P.prod (Measure.pi fun _ : Fin M => rotLaw n)).map fun p =>
    Fin.cons p.1 fun m => surr (U p.1) (p.2 m) p.1

/-- **Theorem A2.** Let `y` be Gaussian with positive definite covariance `A`, and let `U y` be a
model fitted to it, with a fit that does not change when `y` is multiplied by `k ≠ 1`. Suppose that
no group of scaled coefficients is exactly zero. If the map and one surrogate can be exchanged, then
the fitted model is right for `A`, almost surely. -/
theorem right_of_exchangeable {A : Matrix (Idx n) (Idx n) ℝ} (hA : A.PosDef)
    {U : (Idx n → ℝ) → Matrix (Idx n) (Idx n) ℝ} (hUm : Measurable U) (hU : ∀ y, (U y).det ≠ 0)
    {k : ℝ} (hk : 0 < k) (hk1 : k ≠ 1) (hUk : ∀ y, U (k • y) = U y)
    (hpow : ∀ᵐ y ∂gaussCov A, ∀ j, n j ≠ 0 → split (U y *ᵥ y) j ≠ 0)
    (hex : (fittedPair (gaussCov A) U).map Prod.swap = fittedPair (gaussCov A) U) :
    ∀ᵐ y ∂gaussCov A, Right (U y) A := by
  have hk2 : (0 : ℝ) < k ^ 2 := by positivity
  have hA' : (k ^ 2 • A).PosDef := hA.smul hk2
  obtain ⟨c, -, hc⟩ := gaussCov_tilt hA hA'
  rw [← gaussCov_scale hA hk] at hc
  have hinv : (k ^ 2 • A)⁻¹ = (k ^ 2)⁻¹ • A⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [smul_mul_smul_comm, mul_inv_cancel₀ hk2.ne', one_smul,
      mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA.det_pos.ne')]
  have hlin : ∀ (y : Idx n → ℝ) (R : Rotations n),
      surr (U (k • y)) R (k • y) = k • surr (U y) R y := by
    intro y R
    rw [hUk, surr, surr, ← mulVec_smul]
    congr 1
    rw [mulVec_smul]
    funext a
    change (mat (R a.1).1 *ᵥ (k • split (U y *ᵥ y) a.1)) a.2 = _
    rw [mulVec_smul]; rfl
  have h := ratio_shared (gaussCov A) (rotLaw n) (F := fun y R => surr (U y) R y)
    (measurable_surr hUm) (s := fun y => k • y) (by fun_prop) hlin hex
    ((continuous_quad _).measurable.exp.ennreal_ofReal) hc
  have h' := ae_ae_of_ae_prod h
  filter_upwards [h', hpow] with y hy hu
  have hq : ∀ R : Rotations n, form (dualCov (U y) A⁻¹) (rot R (split (U y *ᵥ y)))
      (rot R (split (U y *ᵥ y))) = y ⬝ᵥ A⁻¹ *ᵥ y := by
    have hform : ∀ R : Rotations n, form (dualCov (U y) A⁻¹) (rot R (split (U y *ᵥ y)))
        (rot R (split (U y *ᵥ y))) = surr (U y) R y ⬝ᵥ A⁻¹ *ᵥ surr (U y) R y := by
      intro R
      rw [surr, dot_dual, form, dualCov, mulVec_mulVec, mulVec_mulVec]
    have hae : (fun R : Rotations n => form (dualCov (U y) A⁻¹) (rot R (split (U y *ᵥ y)))
        (rot R (split (U y *ᵥ y)))) =ᵐ[rotLaw n] fun _ => y ⬝ᵥ A⁻¹ *ᵥ y := by
      filter_upwards [hy] with R hR
      rw [hform]
      have hq' : ∀ x, quad (A⁻¹ - (k ^ 2 • A)⁻¹) x = (1 - (k ^ 2)⁻¹) * (1 / 2) * (x ⬝ᵥ A⁻¹ *ᵥ x) := by
        intro x
        rw [hinv, quad, sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
        ring
      have h1 := Real.exp_injective ((ENNReal.ofReal_eq_ofReal_iff (Real.exp_pos _).le
        (Real.exp_pos _).le).mp hR)
      rw [hq', hq'] at h1
      have hne : (1 - (k ^ 2)⁻¹) * (1 / 2) ≠ 0 := by
        have : (k ^ 2)⁻¹ ≠ 1 := by
          intro e
          have e2 : k ^ 2 = 1 := inv_eq_one.mp e
          exact hk1 ((pow_eq_one_iff_of_nonneg hk.le two_ne_zero).mp e2)
        exact mul_ne_zero (sub_ne_zero.mpr this.symm) (by norm_num)
      exact (mul_left_cancel₀ hne h1).symm
    have hcont : Continuous fun R : Rotations n => form (dualCov (U y) A⁻¹)
        (rot R (split (U y *ᵥ y))) (rot R (split (U y *ᵥ y))) := by
      have hc : ∀ a : Idx n, Continuous fun R : Rotations n => rot R (split (U y *ᵥ y)) a.1 a.2 :=
        fun a => (continuous_rot _ a.2).comp (continuous_apply a.1)
      exact continuous_finsetSum _ fun a _ => (hc a).mul
        (continuous_finsetSum _ fun b _ => continuous_const.mul (hc b))
    have : (rotLaw n).IsOpenPosMeasure := by unfold rotLaw; infer_instance
    exact congrFun ((Continuous.ae_eq_iff_eq _ hcont continuous_const).mp hae)
  have hX : (dualCov (U y) A⁻¹)ᵀ = dualCov (U y) A⁻¹ := by
    have : (A⁻¹)ᵀ = A⁻¹ := by
      have := hA.isHermitian.inv
      rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
    simp only [dualCov, transpose_mul, transpose_transpose, this, Matrix.mul_assoc]
  exact right_of_dual hA (hU y) (constant_on_rotations hX hu hq)

/-- Theorem A2 for a collection of `M ≥ 1` surrogates. -/
theorem right_of_exchangeable_joint {A : Matrix (Idx n) (Idx n) ℝ} (hA : A.PosDef)
    {U : (Idx n → ℝ) → Matrix (Idx n) (Idx n) ℝ} (hUm : Measurable U) (hU : ∀ y, (U y).det ≠ 0)
    {k : ℝ} (hk : 0 < k) (hk1 : k ≠ 1) (hUk : ∀ y, U (k • y) = U y)
    (hpow : ∀ᵐ y ∂gaussCov A, ∀ j, n j ≠ 0 → split (U y *ᵥ y) j ≠ 0) {M : ℕ} (hM : 0 < M)
    (hex : Exchangeable (fittedJoint (gaussCov A) U M)) : ∀ᵐ y ∂gaussCov A, Right (U y) A :=
  right_of_exchangeable hA hUm hU hk hk1 hUk hpow
    (pair_of_collection (gaussCov A) (rotLaw n) (F := fun y R => surr (U y) R y)
      (measurable_surr hUm) hM hex)

end Form

end Eigenstrapping
