import EigenstrappingTheory.FittedMoments
import EigenstrappingTheory.Onset
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# The error of a test that uses the fitted model

`f v` is the probability that the test with parameters `ϑ₀ + v` rejects, given the map. `L v` is the
likelihood of the map at `ϑ₀ + v`, divided by that at `ϑ₀`. The estimate is `ϑ₀ + δ`, where `δ` can
depend on the map.

* `Family` : the conditions on `f` and `L`. They hold for every value of the map.
* `first_identity`, `second_identity` : equation (A8). Both follow from exactness of the test with
  the right model.
* `Estimate` : the estimate, written as in equation (A6).
* `fitted_error` : Theorem A3, with a bound on what is left out.
* `mirror_error` : equation (A9).
* `beta_flat` : Corollary A1. The test has size `α` for every law of `y` if `w` is homogeneous and
  rotation keeps the norm of the map. `fitted_error_flat` puts this in the expansion.
* `external_error` : Corollary A2, for a model fitted to another map.
-/

open MeasureTheory Measure Finset Filter Topology Set

set_option linter.unusedSectionVars false

namespace Eigenstrapping

/-! ### Calculus along a line -/

section Line

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {h : V → ℝ} {S : Set V}

/-- First derivative of `h` at `x`, in the direction `v`. -/
noncomputable def D1 (h : V → ℝ) (x v : V) : ℝ := fderiv ℝ h x v

/-- Second derivative of `h` at `x`, in the directions `v` and `w`. -/
noncomputable def D2 (h : V → ℝ) (x v w : V) : ℝ := fderiv ℝ (fderiv ℝ h) x v w

/-- Third derivative of `h` at `x`. -/
noncomputable def D3 (h : V → ℝ) (x u v w : V) : ℝ := fderiv ℝ (fderiv ℝ (fderiv ℝ h)) x u v w

lemma line_hasDeriv (v : V) (t : ℝ) : HasDerivAt (fun t : ℝ => t • v) v t := by
  simpa using (hasDerivAt_id t).smul_const v

lemma line1 (hS : IsOpen S) (hh : ContDiffOn ℝ 2 h S) {v : V} {t : ℝ} (ht : t • v ∈ S) :
    HasDerivAt (fun t : ℝ => h (t • v)) (D1 h (t • v) v) t :=
  ((hh.contDiffAt (hS.mem_nhds ht)).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t
    (line_hasDeriv v t)

lemma line2 (hS : IsOpen S) (hh : ContDiffOn ℝ 2 h S) {v : V} {t : ℝ} (ht : t • v ∈ S) :
    HasDerivAt (fun t : ℝ => D1 h (t • v) v) (D2 h (t • v) v v) t := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ h) (t • v) :=
    (hh.contDiffAt (hS.mem_nhds ht)).fderiv_right (by norm_num)
  have h2 := (h1.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (line_hasDeriv v t)
  simpa [D1, D2] using h2.clm_apply (hasDerivAt_const t v)

lemma line3 (hS : IsOpen S) (hh : ContDiffOn ℝ 3 h S) {v : V} {t : ℝ} (ht : t • v ∈ S) :
    HasDerivAt (fun t : ℝ => D2 h (t • v) v v) (D3 h (t • v) v v v) t := by
  have h1 : ContDiffAt ℝ 2 (fderiv ℝ h) (t • v) :=
    (hh.contDiffAt (hS.mem_nhds ht)).fderiv_right (by norm_num)
  have h2 : ContDiffAt ℝ 1 (fderiv ℝ (fderiv ℝ h)) (t • v) := h1.fderiv_right (by norm_num)
  have h3 := (h2.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (line_hasDeriv v t)
  have h4 := (h3.clm_apply (hasDerivAt_const t v)).clm_apply (hasDerivAt_const t v)
  simpa [D2, D3] using h4

lemma D2_symm (hS : IsOpen S) (hh : ContDiffOn ℝ 2 h S) {x : V} (hx : x ∈ S) (v w : V) :
    D2 h x v w = D2 h x w v :=
  ContDiffAt.isSymmSndFDerivAt (hh.contDiffAt (hS.mem_nhds hx)) (by simp) v w

lemma D1_add (x v w : V) : D1 h x (v + w) = D1 h x v + D1 h x w := map_add _ _ _

lemma D2_add_left (x v v' w : V) : D2 h x (v + v') w = D2 h x v w + D2 h x v' w := by
  simp [D2]

lemma D2_add_right (x v w w' : V) : D2 h x v (w + w') = D2 h x v w + D2 h x v w' := by
  simp [D2]

/-- Taylor's theorem on `[0, 1]`, to second order. -/
lemma taylor_unit {φ φ1 φ2 φ3 : ℝ → ℝ} {C : ℝ} (h1 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ (φ1 t) t)
    (h2 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ1 (φ2 t) t)
    (h3 : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ2 (φ3 t) t) (hC : ∀ t ∈ Icc (0 : ℝ) 1, |φ3 t| ≤ C) :
    |φ 1 - φ 0 - φ1 0 - φ2 0 / 2| ≤ C / 6 := by
  have bound : ∀ {ψ ψ' B B' : ℝ → ℝ}, (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt ψ (ψ' t) t) →
      ψ 0 = 0 → B 0 = 0 → (∀ t, HasDerivAt B (B' t) t) → (∀ t ∈ Icc (0 : ℝ) 1, |ψ' t| ≤ B' t) →
      ∀ t ∈ Icc (0 : ℝ) 1, |ψ t| ≤ B t := by
    intro ψ ψ' B B' hd h0 hB0 hB hb t ht
    exact image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (Ico_subset_Icc_self ht)).hasDerivWithinAt) (by simp [h0, hB0]) hB
      (fun t ht => hb t (Ico_subset_Icc_self ht)) ht
  have a3 := bound (ψ := fun t => φ2 t - φ2 0) (B := fun t => C * t) (B' := fun _ => C)
    (fun t ht => (h3 t ht).sub_const _) (by simp) (by simp)
    (fun t => by simpa using (hasDerivAt_id t).const_mul C) hC
  have a2 := bound (ψ := fun t => φ1 t - φ1 0 - t * φ2 0) (B := fun t => C * t ^ 2 / 2)
    (B' := fun t => C * t) (fun t ht => by
      have h : HasDerivAt (fun t => φ1 t - φ1 0 - t * φ2 0) (φ2 t - 1 * φ2 0) t :=
        ((h2 t ht).sub_const _).sub ((hasDerivAt_id t).mul_const (φ2 0))
      simpa using h) (by simp) (by simp) (fun t => by
      have h : HasDerivAt (fun t => C * t ^ 2 / 2) (C * (((2 : ℕ) : ℝ) * t ^ (2 - 1)) / 2) t :=
        ((hasDerivAt_pow 2 t).const_mul C).div_const 2
      exact h.congr_deriv (by norm_num; ring)) a3
  have a1 := bound (ψ := fun t => φ t - φ 0 - t * φ1 0 - t ^ 2 / 2 * φ2 0)
    (B := fun t => C * t ^ 3 / 6) (B' := fun t => C * t ^ 2 / 2) (fun t ht => by
      have h : HasDerivAt (fun t => φ t - φ 0 - t * φ1 0 - t ^ 2 / 2 * φ2 0)
          (φ1 t - 1 * φ1 0 - ((2 : ℕ) : ℝ) * t ^ (2 - 1) / 2 * φ2 0) t :=
        (((h1 t ht).sub_const _).sub ((hasDerivAt_id t).mul_const (φ1 0))).sub
          (((hasDerivAt_pow 2 t).div_const 2).mul_const (φ2 0))
      exact h.congr_deriv (by norm_num)) (by simp) (by simp) (fun t => by
      have h : HasDerivAt (fun t => C * t ^ 3 / 6) (C * (((3 : ℕ) : ℝ) * t ^ (3 - 1)) / 6) t :=
        ((hasDerivAt_pow 3 t).const_mul C).div_const 6
      exact h.congr_deriv (by norm_num; ring)) a2
  have := a1 1 (by simp)
  convert this using 2 <;> ring

/-- Taylor's theorem to second order, with an explicit remainder. -/
lemma taylor_dir (hS : IsOpen S) (hc : Convex ℝ S) (h0 : (0 : V) ∈ S) (hh : ContDiffOn ℝ 3 h S)
    {K : ℝ} (hK : ∀ x ∈ S, ∀ v, |D3 h x v v v| ≤ K * ‖v‖ ^ 3) {d : V} (hd : d ∈ S) :
    |h d - h 0 - D1 h 0 d - D2 h 0 d d / 2| ≤ K * ‖d‖ ^ 3 / 6 := by
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, t • d ∈ S := fun t ht => by
    have := hc h0 hd (sub_nonneg.mpr ht.2) ht.1 (by ring)
    simpa using this
  have hh2 : ContDiffOn ℝ 2 h S := hh.of_le (by norm_num)
  have h := taylor_unit (φ := fun t => h (t • d)) (φ1 := fun t => D1 h (t • d) d)
    (φ2 := fun t => D2 h (t • d) d d) (φ3 := fun t => D3 h (t • d) d d d) (C := K * ‖d‖ ^ 3)
    (fun t ht => line1 hS hh2 (hmem t ht)) (fun t ht => line2 hS hh2 (hmem t ht))
    (fun t ht => line3 hS hh (hmem t ht)) (fun t ht => hK _ (hmem t ht) d)
  simpa using h

end Line

/-! ### Derivatives of a mean -/

section Mean

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

lemma aesm_deriv {g g1 : ℝ → Ω → ℝ} {r : ℝ} (hm : ∀ t, |t| < r → AEStronglyMeasurable (g t) P)
    (hd : ∀ ω t, |t| < r → HasDerivAt (fun t => g t ω) (g1 t ω) t) {t : ℝ} (ht : |t| < r) :
    AEStronglyMeasurable (g1 t) P := by
  set c := r - |t|
  have hc : 0 < c := sub_pos.mpr ht
  set s : ℕ → ℝ := fun n => c / (n + 2)
  have hs0 : ∀ n, 0 < s n := fun n => by positivity
  have hsc : ∀ n, s n < c := fun n => by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hlim : Tendsto s atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n => (hs0 n).ne'⟩
    exact tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun n ω => (s n)⁻¹ * (g (t + s n) ω - g t ω)) (fun n => ?_)
    (Eventually.of_forall fun ω => ?_)
  · refine ((hm _ ?_).sub (hm t ht)).const_mul _
    calc |t + s n| ≤ |t| + |s n| := abs_add_le _ _
      _ < r := by rw [abs_of_pos (hs0 n)]; have := hsc n; simp only [c] at this; linarith
  · exact (hasDerivAt_iff_tendsto_slope_zero.mp (hd ω t ht)).comp hlim

lemma deriv_mean {g g1 : ℝ → Ω → ℝ} {r : ℝ} {G : Ω → ℝ} (hG : Integrable G P)
    (hi : ∀ t, |t| < r → Integrable (g t) P)
    (hd : ∀ ω t, |t| < r → HasDerivAt (fun t => g t ω) (g1 t ω) t)
    (hb : ∀ ω t, |t| < r → |g1 t ω| ≤ G ω) {t : ℝ} (ht : |t| < r) :
    Integrable (g1 t) P ∧ HasDerivAt (fun t => ∫ ω, g t ω ∂P) (∫ ω, g1 t ω ∂P) t := by
  have hU : {t : ℝ | |t| < r} ∈ 𝓝 t := (isOpen_lt continuous_abs continuous_const).mem_nhds ht
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le hU
    (Filter.eventually_of_mem hU fun t ht => (hi t ht).aestronglyMeasurable) (hi t ht)
    (aesm_deriv (fun t ht => (hi t ht).aestronglyMeasurable) hd ht)
    (Eventually.of_forall fun ω t ht => hb ω t ht) hG (Eventually.of_forall fun ω t ht => hd ω t ht)

lemma int_add3 {a b c : Ω → ℝ} (ha : Integrable a P) (hb : Integrable b P) (hc : Integrable c P) :
    ∫ ω, a ω + b ω + c ω ∂P = ∫ ω, a ω ∂P + ∫ ω, b ω ∂P + ∫ ω, c ω ∂P := by
  have h : Integrable (fun ω => a ω + b ω) P := ha.add hb
  rw [integral_add h hc, integral_add ha hb]

lemma int_sub3 {a b c : Ω → ℝ} (ha : Integrable a P) (hb : Integrable b P) (hc : Integrable c P) :
    ∫ ω, (a ω - b ω - c ω) / 2 ∂P = (∫ ω, a ω ∂P - ∫ ω, b ω ∂P - ∫ ω, c ω ∂P) / 2 := by
  have h : Integrable (fun ω => a ω - b ω) P := ha.sub hb
  rw [integral_div, integral_sub h hc, integral_sub ha hb]

/-- If a mean does not change with `t`, then its first two derivatives are zero. -/
lemma const_mean {g g1 g2 : ℝ → Ω → ℝ} {r c : ℝ} (hr : 0 < r) {G : Ω → ℝ} (hG : Integrable G P)
    (hi : ∀ t, |t| < r → Integrable (g t) P)
    (hd : ∀ ω t, |t| < r → HasDerivAt (fun t => g t ω) (g1 t ω) t)
    (hd2 : ∀ ω t, |t| < r → HasDerivAt (fun t => g1 t ω) (g2 t ω) t)
    (hb : ∀ ω t, |t| < r → |g1 t ω| ≤ G ω) (hb2 : ∀ ω t, |t| < r → |g2 t ω| ≤ G ω)
    (hc : ∀ t, |t| < r → ∫ ω, g t ω ∂P = c) :
    ∫ ω, g1 0 ω ∂P = 0 ∧ ∫ ω, g2 0 ω ∂P = 0 := by
  have zero : ∀ {φ : ℝ → ℝ} {φ' c t : ℝ}, (∀ t, |t| < r → φ t = c) → |t| < r → HasDerivAt φ φ' t →
      φ' = 0 := by
    intro φ φ' c t hφ ht h
    have hU : {t : ℝ | |t| < r} ∈ 𝓝 t := (isOpen_lt continuous_abs continuous_const).mem_nhds ht
    exact h.unique ((hasDerivAt_const t c).congr_of_eventuallyEq
      (Filter.eventually_of_mem hU fun t ht => hφ t ht))
  have h1 : ∀ t, |t| < r → ∫ ω, g1 t ω ∂P = 0 := fun t ht =>
    zero hc ht (deriv_mean hG hi hd hb ht).2
  have h0 : |(0 : ℝ)| < r := by simpa using hr
  exact ⟨h1 0 h0, zero h1 h0
    (deriv_mean hG (fun t ht => (deriv_mean hG hi hd hb ht).1) hd2 hb2 h0).2⟩

end Mean

/-! ### The conditions -/

section Family

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {f L : V → Ω → ℝ} {S : Set V} {α K : ℝ} {G : Ω → ℝ}

/-- The conditions of Theorem A3. `exact` says that the test has size `α` when the model is right,
which is Theorem 1. -/
structure Family (P : Measure Ω) (f L : V → Ω → ℝ) (S : Set V) (α K : ℝ) (G : Ω → ℝ) : Prop where
  isOpen : IsOpen S
  convex : Convex ℝ S
  zero_mem : (0 : V) ∈ S
  f_smooth : ∀ ω, ContDiffOn ℝ 3 (fun v => f v ω) S
  L_smooth : ∀ ω, ContDiffOn ℝ 2 (fun v => L v ω) S
  f_meas : ∀ v ∈ S, AEStronglyMeasurable (f v) P
  L_meas : ∀ v ∈ S, AEStronglyMeasurable (L v) P
  f_le : ∀ x ∈ S, ∀ ω, |f x ω| ≤ K
  f1_le : ∀ x ∈ S, ∀ ω v, |D1 (fun v => f v ω) x v| ≤ K * ‖v‖
  f2_le : ∀ x ∈ S, ∀ ω v w, |D2 (fun v => f v ω) x v w| ≤ K * ‖v‖ * ‖w‖
  f3_le : ∀ x ∈ S, ∀ ω v, |D3 (fun v => f v ω) x v v v| ≤ K * ‖v‖ ^ 3
  G_int : Integrable G P
  L_le : ∀ x ∈ S, ∀ ω, |L x ω| ≤ G ω
  L1_le : ∀ x ∈ S, ∀ ω v, |D1 (fun v => L v ω) x v| ≤ G ω * ‖v‖
  L2_le : ∀ x ∈ S, ∀ ω v w, |D2 (fun v => L v ω) x v w| ≤ G ω * ‖v‖ * ‖w‖
  L_zero : ∀ ω, L 0 ω = 1
  mass : ∀ v ∈ S, ∫ ω, L v ω ∂P = 1
  exact : ∀ v ∈ S, ∫ ω, f v ω * L v ω ∂P = α

/-- The derivative of the log-likelihood at `ϑ₀`, in the direction `v`. -/
noncomputable def scoreAt (L : V → Ω → ℝ) (v : V) (ω : Ω) : ℝ := D1 (fun v => L v ω) 0 v

/-- First derivative of the rejection probability. -/
noncomputable def df (f : V → Ω → ℝ) (v : V) (ω : Ω) : ℝ := D1 (fun v => f v ω) 0 v

/-- Second derivative of a function of the parameters, at `ϑ₀`. -/
noncomputable def ddf (f : V → Ω → ℝ) (v w : V) (ω : Ω) : ℝ := D2 (fun v => f v ω) 0 v w

/-- The size of the test with the model `ϑ₀`, for maps from the model `ϑ₀ + v`. -/
noncomputable def beta (P : Measure Ω) (f L : V → Ω → ℝ) (v : V) : ℝ := ∫ ω, f 0 ω * L v ω ∂P

/-- First derivative of `beta` at zero. -/
noncomputable def beta1 (P : Measure Ω) (f L : V → Ω → ℝ) (v : V) : ℝ :=
  ∫ ω, f 0 ω * scoreAt L v ω ∂P

/-- Second derivative of `beta` at zero. -/
noncomputable def beta2 (P : Measure Ω) (f L : V → Ω → ℝ) (v w : V) : ℝ :=
  ∫ ω, f 0 ω * ddf L v w ω ∂P

lemma Family.interval (H : Family P f L S α K G) (v : V) :
    ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, |t| < r → t • v ∈ S := by
  have hc : Continuous fun t : ℝ => t • v := by fun_prop
  have h := (H.isOpen.preimage hc).mem_nhds (by simpa using H.zero_mem : (0 : ℝ) ∈ _)
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp h
  exact ⟨r, hr, fun t ht => h (by simpa [Real.dist_eq] using ht)⟩

lemma Family.K_nonneg (H : Family P f L S α K G) : 0 ≤ K := by
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  exact (abs_nonneg _).trans (H.f_le 0 H.zero_mem (Classical.arbitrary Ω))

lemma Family.G_nonneg (H : Family P f L S α K G) (ω : Ω) : 0 ≤ G ω :=
  (abs_nonneg _).trans (H.L_le 0 H.zero_mem ω)

lemma Family.L_int (H : Family P f L S α K G) {v : V} (hv : v ∈ S) : Integrable (L v) P :=
  H.G_int.mono' (H.L_meas v hv) (Eventually.of_forall (H.L_le v hv))

lemma Family.f_int (H : Family P f L S α K G) {v : V} (hv : v ∈ S) : Integrable (f v) P :=
  (integrable_const K).mono' (H.f_meas v hv) (Eventually.of_forall (H.f_le v hv))

lemma Family.smooth2 (H : Family P f L S α K G) (ω : Ω) : ContDiffOn ℝ 2 (fun v => f v ω) S :=
  (H.f_smooth ω).of_le (by norm_num)

/-- The mean of a function of the map, multiplied by the likelihood, along a line. -/
lemma Family.weighted (H : Family P f L S α K G) {g : Ω → ℝ} (hg : AEStronglyMeasurable g P)
    {C : ℝ} (hC : ∀ ω, |g ω| ≤ C) {v : V} {r : ℝ} (hr : ∀ t : ℝ, |t| < r → t • v ∈ S) {t : ℝ}
    (ht : |t| < r) :
    (Integrable (fun ω => g ω * D1 (fun v => L v ω) (t • v) v) P ∧
      HasDerivAt (fun t : ℝ => ∫ ω, g ω * L (t • v) ω ∂P)
        (∫ ω, g ω * D1 (fun v => L v ω) (t • v) v ∂P) t) ∧
    (Integrable (fun ω => g ω * D2 (fun v => L v ω) (t • v) v v) P ∧
      HasDerivAt (fun t : ℝ => ∫ ω, g ω * D1 (fun v => L v ω) (t • v) v ∂P)
        (∫ ω, g ω * D2 (fun v => L v ω) (t • v) v v ∂P) t) := by
  have hi : ∀ t : ℝ, |t| < r → Integrable (fun ω => g ω * L (t • v) ω) P := fun t ht =>
    (H.L_int (hr t ht)).bdd_mul hg (Eventually.of_forall hC)
  have b1 : ∀ ω (t : ℝ), |t| < r →
      |g ω * D1 (fun v => L v ω) (t • v) v| ≤ C * ‖v‖ * G ω := fun ω t ht => by
    rw [abs_mul]
    calc _ ≤ C * (G ω * ‖v‖) := mul_le_mul (hC ω) (H.L1_le _ (hr t ht) ω v) (abs_nonneg _)
          ((abs_nonneg _).trans (hC ω))
      _ = _ := by ring
  have b2 : ∀ ω (t : ℝ), |t| < r →
      |g ω * D2 (fun v => L v ω) (t • v) v v| ≤ C * ‖v‖ * ‖v‖ * G ω := fun ω t ht => by
    rw [abs_mul]
    calc _ ≤ C * (G ω * ‖v‖ * ‖v‖) := mul_le_mul (hC ω) (H.L2_le _ (hr t ht) ω v v)
          (abs_nonneg _) ((abs_nonneg _).trans (hC ω))
      _ = _ := by ring
  have d1 : ∀ ω (t : ℝ), |t| < r → HasDerivAt (fun t : ℝ => g ω * L (t • v) ω)
      (g ω * D1 (fun v => L v ω) (t • v) v) t := fun ω t ht =>
    (line1 H.isOpen (H.L_smooth ω) (hr t ht)).const_mul _
  have d2 : ∀ ω (t : ℝ), |t| < r → HasDerivAt (fun t : ℝ => g ω * D1 (fun v => L v ω) (t • v) v)
      (g ω * D2 (fun v => L v ω) (t • v) v v) t := fun ω t ht =>
    (line2 H.isOpen (H.L_smooth ω) (hr t ht)).const_mul _
  have a1 := fun t ht => deriv_mean (H.G_int.const_mul (C * ‖v‖)) hi d1 b1 (t := t) ht
  exact ⟨a1 t ht, deriv_mean (H.G_int.const_mul (C * ‖v‖ * ‖v‖)) (fun t ht => (a1 t ht).1) d2 b2 ht⟩

lemma Family.score_meas (H : Family P f L S α K G) (v : V) :
    Integrable (scoreAt L v) P := by
  obtain ⟨r, hr, hv⟩ := H.interval v
  have := (H.weighted (g := fun _ => 1) aestronglyMeasurable_const (C := 1) (by simp) hv
    (t := 0) (by simpa)).1.1
  simp only [one_mul, zero_smul] at this
  exact this

lemma Family.ddL_diag (H : Family P f L S α K G) (v : V) : Integrable (ddf L v v) P := by
  obtain ⟨r, hr, hv⟩ := H.interval v
  have := (H.weighted (g := fun _ => 1) aestronglyMeasurable_const (C := 1) (by simp) hv
    (t := 0) (by simpa)).2.1
  simp only [one_mul, zero_smul] at this
  exact this

/-- The score has mean zero. -/
lemma Family.score_mean (H : Family P f L S α K G) (v : V) : ∫ ω, scoreAt L v ω ∂P = 0 := by
  obtain ⟨r, hr, hv⟩ := H.interval v
  have h := (H.weighted (g := fun _ => 1) aestronglyMeasurable_const (C := 1) (by simp) hv
    (t := 0) (by simpa)).1.2
  simp only [one_mul, zero_smul] at h
  have hU : {t : ℝ | |t| < r} ∈ 𝓝 (0 : ℝ) :=
    (isOpen_lt continuous_abs continuous_const).mem_nhds (by simpa)
  exact h.unique ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq
    (Filter.eventually_of_mem hU fun t ht => H.mass _ (hv t ht)))

lemma Family.df_meas (H : Family P f L S α K G) (v : V) : AEStronglyMeasurable (df f v) P := by
  obtain ⟨r, hr, hv⟩ := H.interval v
  have := aesm_deriv (P := P) (g := fun t ω => f (t • v) ω)
    (g1 := fun t ω => D1 (fun v => f v ω) (t • v) v) (r := r)
    (fun t ht => H.f_meas _ (hv t ht))
    (fun ω t ht => line1 H.isOpen (H.smooth2 ω) (hv t ht)) (t := 0) (by simpa)
  simp only [zero_smul] at this
  exact this

lemma Family.ddf_diag (H : Family P f L S α K G) (v : V) :
    AEStronglyMeasurable (ddf f v v) P := by
  obtain ⟨r, hr, hv⟩ := H.interval v
  have h1 := fun t (ht : |t| < r) => aesm_deriv (P := P) (g := fun t ω => f (t • v) ω)
    (g1 := fun t ω => D1 (fun v => f v ω) (t • v) v) (r := r)
    (fun t ht => H.f_meas _ (hv t ht))
    (fun ω t ht => line1 H.isOpen (H.smooth2 ω) (hv t ht)) (t := t) ht
  have := aesm_deriv (P := P) (g := fun t ω => D1 (fun v => f v ω) (t • v) v)
    (g1 := fun t ω => D2 (fun v => f v ω) (t • v) v v) (r := r) h1
    (fun ω t ht => line2 H.isOpen (H.smooth2 ω) (hv t ht)) (t := 0) (by simpa)
  simp only [zero_smul] at this
  exact this

lemma polar {h : V → ℝ} (hS : IsOpen S) (hh : ContDiffOn ℝ 2 h S) (h0 : (0 : V) ∈ S) (v w : V) :
    D2 h 0 v w = (D2 h 0 (v + w) (v + w) - D2 h 0 v v - D2 h 0 w w) / 2 := by
  rw [D2_add_left, D2_add_right, D2_add_right, D2_symm hS hh h0 w v]; ring

lemma Family.ddf_polar (H : Family P f L S α K G) (v w : V) (ω : Ω) :
    ddf f v w ω = (ddf f (v + w) (v + w) ω - ddf f v v ω - ddf f w w ω) / 2 :=
  polar H.isOpen (H.smooth2 ω) H.zero_mem v w

lemma Family.ddL_polar (H : Family P f L S α K G) (v w : V) (ω : Ω) :
    ddf L v w ω = (ddf L (v + w) (v + w) ω - ddf L v v ω - ddf L w w ω) / 2 :=
  polar H.isOpen (H.L_smooth ω) H.zero_mem v w

lemma Family.ddf_meas (H : Family P f L S α K G) (v w : V) :
    AEStronglyMeasurable (ddf f v w) P := by
  have e : ddf f v w = fun ω => (ddf f (v + w) (v + w) ω - ddf f v v ω - ddf f w w ω) * 2⁻¹ :=
    funext fun ω => by rw [H.ddf_polar v w ω, div_eq_mul_inv]
  rw [e]
  exact (((H.ddf_diag _).sub (H.ddf_diag _)).sub (H.ddf_diag _)).mul_const _

lemma Family.ddL_int (H : Family P f L S α K G) (v w : V) : Integrable (ddf L v w) P := by
  have e : ddf L v w = fun ω => (ddf L (v + w) (v + w) ω - ddf L v v ω - ddf L w w ω) * 2⁻¹ :=
    funext fun ω => by rw [H.ddL_polar v w ω, div_eq_mul_inv]
  rw [e]
  exact (((H.ddL_diag _).sub (H.ddL_diag _)).sub (H.ddL_diag _)).mul_const _

lemma Family.df_le (H : Family P f L S α K G) (v : V) (ω : Ω) : |df f v ω| ≤ K * ‖v‖ :=
  H.f1_le 0 H.zero_mem ω v

lemma Family.ddf_le (H : Family P f L S α K G) (v w : V) (ω : Ω) :
    |ddf f v w ω| ≤ K * ‖v‖ * ‖w‖ := H.f2_le 0 H.zero_mem ω v w

lemma Family.df_int (H : Family P f L S α K G) (v : V) : Integrable (df f v) P :=
  (integrable_const _).mono' (H.df_meas v) (Eventually.of_forall (H.df_le v))

lemma Family.ddf_int (H : Family P f L S α K G) (v w : V) : Integrable (ddf f v w) P :=
  (integrable_const _).mono' (H.ddf_meas v w) (Eventually.of_forall (H.ddf_le v w))

lemma Family.df_mul (H : Family P f L S α K G) (v : V) {g : Ω → ℝ} (hg : Integrable g P) :
    Integrable (fun ω => g ω * df f v ω) P :=
  hg.mul_bdd (H.df_meas v) (Eventually.of_forall (H.df_le v))

lemma Family.ddf_mul (H : Family P f L S α K G) (v w : V) {g : Ω → ℝ} (hg : Integrable g P) :
    Integrable (fun ω => g ω * ddf f v w ω) P :=
  hg.mul_bdd (H.ddf_meas v w) (Eventually.of_forall (H.ddf_le v w))

lemma Family.f0_mul (H : Family P f L S α K G) {g : Ω → ℝ} (hg : Integrable g P) :
    Integrable (fun ω => f 0 ω * g ω) P :=
  hg.bdd_mul (H.f_meas 0 H.zero_mem) (Eventually.of_forall (H.f_le 0 H.zero_mem))

/-- `beta1` and `beta2` are the derivatives of `beta`. -/
theorem Family.beta_deriv (H : Family P f L S α K G) (v : V) :
    HasDerivAt (fun t : ℝ => beta P f L (t • v)) (beta1 P f L v) 0 ∧
    HasDerivAt (fun t : ℝ => ∫ ω, f 0 ω * D1 (fun v => L v ω) (t • v) v ∂P) (beta2 P f L v v) 0 := by
  obtain ⟨r, hr, hv⟩ := H.interval v
  have h := H.weighted (H.f_meas 0 H.zero_mem) (H.f_le 0 H.zero_mem) hv (t := 0) (by simpa)
  have h1 := h.1.2
  have h2 := h.2.2
  simp only [zero_smul] at h1 h2
  exact ⟨h1, h2⟩

/-- Both identities along one direction. -/
lemma Family.identities (H : Family P f L S α K G) (v : V) :
    ∫ ω, df f v ω + f 0 ω * scoreAt L v ω ∂P = 0 ∧
    ∫ ω, ddf f v v ω + 2 * (df f v ω * scoreAt L v ω) + f 0 ω * ddf L v v ω ∂P = 0 := by
  obtain ⟨r, hr, hv⟩ := H.interval v
  have hK := H.K_nonneg
  have hn := norm_nonneg v
  have key := const_mean (P := P) (g := fun t ω => f (t • v) ω * L (t • v) ω)
    (g1 := fun t ω => D1 (fun v => f v ω) (t • v) v * L (t • v) ω
      + f (t • v) ω * D1 (fun v => L v ω) (t • v) v)
    (g2 := fun t ω => (D2 (fun v => f v ω) (t • v) v v * L (t • v) ω
        + D1 (fun v => f v ω) (t • v) v * D1 (fun v => L v ω) (t • v) v)
      + (D1 (fun v => f v ω) (t • v) v * D1 (fun v => L v ω) (t • v) v
        + f (t • v) ω * D2 (fun v => L v ω) (t • v) v v))
    hr (H.G_int.const_mul (K * (2 * ‖v‖ + 4 * ‖v‖ ^ 2)))
    (fun t ht => (H.L_int (hv t ht)).bdd_mul (H.f_meas _ (hv t ht))
      (Eventually.of_forall (H.f_le _ (hv t ht))))
    (fun ω t ht => (line1 H.isOpen (H.smooth2 ω) (hv t ht)).mul
      (line1 H.isOpen (H.L_smooth ω) (hv t ht)))
    (fun ω t ht => ((line2 H.isOpen (H.smooth2 ω) (hv t ht)).mul
      (line1 H.isOpen (H.L_smooth ω) (hv t ht))).add
        ((line1 H.isOpen (H.smooth2 ω) (hv t ht)).mul
      (line2 H.isOpen (H.L_smooth ω) (hv t ht)))) ?_ ?_ (fun t ht => H.exact _ (hv t ht))
  · have h1 := key.1
    have h2 := key.2
    simp only [zero_smul, H.L_zero, mul_one] at h1 h2
    refine ⟨h1, ?_⟩
    rw [← h2]
    exact integral_congr_ae (Eventually.of_forall fun ω => by simp only [ddf, df, scoreAt]; ring)
  · intro ω t ht
    have hG := H.G_nonneg ω
    have hx := hv t ht
    have a := mul_le_mul (H.f1_le _ hx ω v) (H.L_le _ hx ω) (abs_nonneg _) (by positivity)
    have b := mul_le_mul (H.f_le _ hx ω) (H.L1_le _ hx ω v) (abs_nonneg _) hK
    rw [← abs_mul] at a b
    have c := abs_add_le (D1 (fun v => f v ω) (t • v) v * L (t • v) ω)
      (f (t • v) ω * D1 (fun v => L v ω) (t • v) v)
    have e : 0 ≤ K * (4 * ‖v‖ ^ 2) * G ω := by positivity
    nlinarith [a, b, c, e]
  · intro ω t ht
    have hG := H.G_nonneg ω
    have hx := hv t ht
    have a := mul_le_mul (H.f2_le _ hx ω v v) (H.L_le _ hx ω) (abs_nonneg _) (by positivity)
    have b := mul_le_mul (H.f1_le _ hx ω v) (H.L1_le _ hx ω v) (abs_nonneg _) (by positivity)
    have d := mul_le_mul (H.f_le _ hx ω) (H.L2_le _ hx ω v v) (abs_nonneg _) hK
    rw [← abs_mul] at a b d
    have c := (abs_add_le _ _).trans (add_le_add (abs_add_le
      (D2 (fun v => f v ω) (t • v) v v * L (t • v) ω)
      (D1 (fun v => f v ω) (t • v) v * D1 (fun v => L v ω) (t • v) v))
      (abs_add_le (D1 (fun v => f v ω) (t • v) v * D1 (fun v => L v ω) (t • v) v)
        (f (t • v) ω * D2 (fun v => L v ω) (t • v) v v)))
    have e : 0 ≤ K * (2 * ‖v‖) * G ω := by positivity
    refine c.trans ?_
    nlinarith [a, b, d, e]

/-- **Equation (A8), first part.** The mean slope of `f` is minus the slope of `beta`. -/
theorem first_identity (H : Family P f L S α K G) (v : V) :
    ∫ ω, df f v ω ∂P = -beta1 P f L v := by
  have h := (H.identities v).1
  rw [integral_add (H.df_int v) (H.f0_mul (H.score_meas v))] at h
  rw [beta1]; linarith

/-- **Equation (A8), second part.** -/
theorem second_identity (H : Family P f L S α K G) (v w : V) :
    ∫ ω, ddf f v w ω ∂P + ∫ ω, scoreAt L w ω * df f v ω ∂P + ∫ ω, scoreAt L v ω * df f w ω ∂P
      + beta2 P f L v w = 0 := by
  have q : ∀ v, ∫ ω, ddf f v v ω ∂P + 2 * ∫ ω, scoreAt L v ω * df f v ω ∂P + beta2 P f L v v = 0 := by
    intro v
    have h := (H.identities v).2
    have i1 := H.ddf_int v v
    have i2 := (H.df_mul v (H.score_meas v)).const_mul 2
    have e : (fun ω => ddf f v v ω + 2 * (df f v ω * scoreAt L v ω) + f 0 ω * ddf L v v ω)
        = fun ω => ddf f v v ω + 2 * (scoreAt L v ω * df f v ω) + f 0 ω * ddf L v v ω := by
      funext ω; ring
    rw [e, int_add3 i1 i2 (H.f0_mul (H.ddL_int v v)), integral_const_mul] at h
    exact h
  have hvw := q (v + w)
  have hv := q v
  have hw := q w
  have e1 : ∫ ω, ddf f v w ω ∂P = (∫ ω, ddf f (v + w) (v + w) ω ∂P - ∫ ω, ddf f v v ω ∂P
      - ∫ ω, ddf f w w ω ∂P) / 2 := by
    rw [← int_sub3 (H.ddf_int _ _) (H.ddf_int _ _) (H.ddf_int _ _)]
    exact integral_congr_ae (Eventually.of_forall fun ω => H.ddf_polar v w ω)
  have i3 := fun v w => H.f0_mul (H.ddL_int v w)
  have e2 : beta2 P f L v w = (beta2 P f L (v + w) (v + w) - beta2 P f L v v
      - beta2 P f L w w) / 2 := by
    rw [beta2, beta2, beta2, beta2, ← int_sub3 (i3 _ _) (i3 _ _) (i3 _ _)]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [H.ddL_polar v w ω]; ring
  have s := fun v w => H.df_mul w (H.score_meas v)
  have e3 : ∫ ω, scoreAt L (v + w) ω * df f (v + w) ω ∂P = ∫ ω, scoreAt L v ω * df f v ω ∂P
      + ∫ ω, scoreAt L v ω * df f w ω ∂P + (∫ ω, scoreAt L w ω * df f v ω ∂P
      + ∫ ω, scoreAt L w ω * df f w ω ∂P) := by
    rw [← integral_add (s v v) (s v w), ← integral_add (s w v) (s w w)]
    have a : Integrable (fun ω => scoreAt L v ω * df f v ω + scoreAt L v ω * df f w ω) P :=
      (s v v).add (s v w)
    have b : Integrable (fun ω => scoreAt L w ω * df f v ω + scoreAt L w ω * df f w ω) P :=
      (s w v).add (s w w)
    rw [← integral_add a b]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [scoreAt, df, D1_add]; ring
  rw [e1, e2]
  rw [e3] at hvw
  linarith

end Family

/-! ### The expansion -/

section Expansion

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {f L : EuclideanSpace ℝ ι → Ω → ℝ} {S : Set (EuclideanSpace ℝ ι)} {α K : ℝ} {G : Ω → ℝ}

/-- The direction of one parameter. -/
noncomputable def dir (k : ι) : EuclideanSpace ℝ ι := EuclideanSpace.single k 1

/-- The covariance of two functions of the map. -/
noncomputable def cov2 (P : Measure Ω) (g h : Ω → ℝ) : ℝ :=
  ∫ ω, g ω * h ω ∂P - (∫ ω, g ω ∂P) * ∫ ω, h ω ∂P

/-- An estimate `ϑ₀ + δ`, written as in equation (A6): `b` is its bias, `J` is the inverse of the
information matrix, and `ε` is the noise that an efficient estimate does not have. -/
structure Estimate (P : Measure Ω) (L : EuclideanSpace ℝ ι → Ω → ℝ) (S : Set (EuclideanSpace ℝ ι))
    (δ : Ω → EuclideanSpace ℝ ι) (b : ι → ℝ) (J : ι → ι → ℝ) (ε : ι → Ω → ℝ) : Prop where
  mem : ∀ ω, δ ω ∈ S
  split : ∀ ω k, δ ω k = b k + ∑ l, J k l * scoreAt L (dir l) ω + ε k ω
  symm : ∀ k l, J k l = J l k
  info : ∀ k l, ∑ m, J k m * ∫ ω, scoreAt L (dir m) ω * scoreAt L (dir l) ω ∂P = if k = l then 1 else 0
  score_sq : ∀ k, MemLp (scoreAt L (dir k)) 2 P
  noise_sq : ∀ k, MemLp (ε k) 2 P
  noise_mean : ∀ k, ∫ ω, ε k ω ∂P = 0
  noise_score : ∀ k l, ∫ ω, scoreAt L (dir l) ω * ε k ω ∂P = 0
  cube : Integrable (fun ω => ‖δ ω‖ ^ 3) P

lemma D1_sum (h : EuclideanSpace ℝ ι → ℝ) (x d : EuclideanSpace ℝ ι) :
    D1 h x d = ∑ k, d k * D1 h x (dir k) := by
  have e : d = ∑ k, d k • dir k := by
    conv_lhs => rw [← (EuclideanSpace.basisFun ι ℝ).sum_repr d]
    simp [dir]
  conv_lhs => rw [e]
  simp only [D1, _root_.map_sum, _root_.map_smul, smul_eq_mul]

lemma D2_sum (h : EuclideanSpace ℝ ι → ℝ) (x d : EuclideanSpace ℝ ι) :
    D2 h x d d = ∑ k, ∑ l, d k * d l * D2 h x (dir k) (dir l) := by
  have e : d = ∑ k, d k • dir k := by
    conv_lhs => rw [← (EuclideanSpace.basisFun ι ℝ).sum_repr d]
    simp [dir]
  have a : ∀ v, D2 h x d v = ∑ k, d k * D2 h x (dir k) v := fun v => by
    conv_lhs => rw [e]
    simp only [D2, _root_.map_sum, _root_.map_smul, _root_.sum_apply, _root_.smul_apply, smul_eq_mul]
  have c : ∀ v, D2 h x v d = ∑ k, d k * D2 h x v (dir k) := fun v => by
    conv_lhs => rw [e]
    simp only [D2, _root_.map_sum, _root_.map_smul, smul_eq_mul]
  rw [a]
  refine sum_congr rfl fun k _ => ?_
  rw [c, mul_sum]
  exact sum_congr rfl fun l _ => by ring

variable {δ : Ω → EuclideanSpace ℝ ι} {b : ι → ℝ} {J : ι → ι → ℝ} {ε : ι → Ω → ℝ}

lemma Estimate.part_sq (E : Estimate P L S δ b J ε) (k : ι) :
    MemLp (fun ω => ∑ l, J k l * scoreAt L (dir l) ω) 2 P :=
  memLp_finsetSum _ fun l _ => (E.score_sq l).const_mul _

lemma Estimate.memLp (E : Estimate P L S δ b J ε) (k : ι) : MemLp (fun ω => δ ω k) 2 P := by
  have e : (fun ω => δ ω k) = fun ω => b k + ∑ l, J k l * scoreAt L (dir l) ω + ε k ω :=
    funext fun ω => E.split ω k
  rw [e]
  exact ((memLp_const (b k)).add (E.part_sq k)).add (E.noise_sq k)

lemma Estimate.int (E : Estimate P L S δ b J ε) (k : ι) : Integrable (fun ω => δ ω k) P :=
  (E.memLp k).integrable (by norm_num)

lemma Estimate.int2 (E : Estimate P L S δ b J ε) (k l : ι) :
    Integrable (fun ω => δ ω k * δ ω l) P := (E.memLp k).integrable_mul (E.memLp l)

/-- The mean product of two errors: squared bias, the variance of an efficient estimate, and the
variance of the rest. -/
lemma Estimate.second (H : Family P f L S α K G) (E : Estimate P L S δ b J ε) (k l : ι) :
    ∫ ω, δ ω k * δ ω l ∂P = b k * b l + J k l + ∫ ω, ε k ω * ε l ω ∂P := by
  set s : ι → Ω → ℝ := fun k ω => ∑ m, J k m * scoreAt L (dir m) ω
  have is : ∀ k, Integrable (s k) P := fun k => (E.part_sq k).integrable (by norm_num)
  have ie : ∀ k, Integrable (ε k) P := fun k => (E.noise_sq k).integrable (by norm_num)
  have iss : Integrable (fun ω => s k ω * s l ω) P := (E.part_sq k).integrable_mul (E.part_sq l)
  have iee : Integrable (fun ω => ε k ω * ε l ω) P := (E.noise_sq k).integrable_mul (E.noise_sq l)
  have ise : ∀ k l, Integrable (fun ω => s k ω * ε l ω) P := fun k l =>
    (E.part_sq k).integrable_mul (E.noise_sq l)
  have ms : ∀ k, ∫ ω, s k ω ∂P = 0 := fun k => by
    rw [integral_finsetSum _ fun m _ => (H.score_meas _).const_mul _]
    refine sum_eq_zero fun m _ => ?_
    rw [integral_const_mul, H.score_mean, mul_zero]
  have mse : ∀ k l, ∫ ω, s k ω * ε l ω ∂P = 0 := fun k l => by
    simp only [s, sum_mul, mul_assoc]
    have i : ∀ m, Integrable (fun ω => J k m * (scoreAt L (dir m) ω * ε l ω)) P := fun m =>
      ((E.score_sq m).integrable_mul (E.noise_sq l)).const_mul _
    rw [integral_finsetSum _ fun m _ => i m]
    refine sum_eq_zero fun m _ => ?_
    rw [integral_const_mul, E.noise_score, mul_zero]
  have iscr : ∀ m p, Integrable (fun ω => scoreAt L (dir m) ω * scoreAt L (dir p) ω) P := fun m p =>
    (E.score_sq m).integrable_mul (E.score_sq p)
  have mss : ∫ ω, s k ω * s l ω ∂P = J k l := by
    have e : (fun ω => s k ω * s l ω) = fun ω =>
        ∑ p, J l p * ∑ m, J k m * (scoreAt L (dir m) ω * scoreAt L (dir p) ω) := by
      funext ω
      simp only [s]
      rw [mul_sum]
      refine sum_congr rfl fun p _ => ?_
      rw [sum_mul, mul_sum]
      exact sum_congr rfl fun m _ => by ring
    rw [e, integral_finsetSum _ fun p _ => (integrable_finsetSum _ fun m _ =>
      (iscr m p).const_mul _).const_mul _]
    have h : ∀ p, ∫ ω, J l p * ∑ m, J k m * (scoreAt L (dir m) ω * scoreAt L (dir p) ω) ∂P
        = J l p * if k = p then 1 else 0 := fun p => by
      rw [integral_const_mul, integral_finsetSum _ fun m _ => (iscr m p).const_mul _, ← E.info]
      simp only [integral_const_mul]
    rw [sum_congr rfl fun p _ => h p]
    simp [E.symm l k]
  have e : (fun ω => δ ω k * δ ω l) = fun ω => (b k * b l + b k * s l ω + b k * ε l ω)
      + (b l * s k ω + s k ω * s l ω + s k ω * ε l ω)
      + (b l * ε k ω + s l ω * ε k ω + ε k ω * ε l ω) := by
    funext ω
    rw [E.split, E.split]; simp only [s]; ring
  have i1 : Integrable (fun ω => b k * b l + b k * s l ω + b k * ε l ω) P :=
    ((integrable_const _).add ((is l).const_mul _)).add ((ie l).const_mul _)
  have i2 : Integrable (fun ω => b l * s k ω + s k ω * s l ω + s k ω * ε l ω) P :=
    (((is k).const_mul _).add iss).add (ise k l)
  have i3 : Integrable (fun ω => b l * ε k ω + s l ω * ε k ω + ε k ω * ε l ω) P :=
    (((ie k).const_mul _).add (ise l k)).add iee
  rw [e, int_add3 i1 i2 i3, int_add3 (integrable_const _) ((is l).const_mul _) ((ie l).const_mul _),
    int_add3 ((is k).const_mul _) iss (ise k l), int_add3 ((ie k).const_mul _) (ise l k) iee]
  simp only [integral_const_mul, ms, mse, mss, E.noise_mean, integral_const, probReal_univ]
  simp

/-- The terms that the expansion keeps. -/
noncomputable def lead (P : Measure Ω) (f L : EuclideanSpace ℝ ι → Ω → ℝ)
    (δ : Ω → EuclideanSpace ℝ ι) (b : ι → ℝ) (J : ι → ι → ℝ) (ε : ι → Ω → ℝ) : ℝ :=
  -∑ k, b k * beta1 P f L (dir k) - (∑ k, ∑ l, J k l * beta2 P f L (dir k) (dir l)) / 2
    + ∑ k, ∫ ω, ε k ω * df f (dir k) ω ∂P
    + (∑ k, ∑ l, (∫ ω, ε k ω * ε l ω ∂P) * ∫ ω, ddf f (dir k) (dir l) ω ∂P) / 2
    + (∑ k, ∑ l, b k * b l * ∫ ω, ddf f (dir k) (dir l) ω ∂P) / 2
    + (∑ k, ∑ l, cov2 P (fun ω => δ ω k * δ ω l) (ddf f (dir k) (dir l))) / 2

lemma first_part (H : Family P f L S α K G) (E : Estimate P L S δ b J ε) (k : ι) :
    ∫ ω, δ ω k * df f (dir k) ω ∂P = -(b k * beta1 P f L (dir k))
      + ∑ l, J k l * ∫ ω, scoreAt L (dir l) ω * df f (dir k) ω ∂P
      + ∫ ω, ε k ω * df f (dir k) ω ∂P := by
  have e : (fun ω => δ ω k * df f (dir k) ω) = fun ω => b k * df f (dir k) ω
      + ∑ l, J k l * (scoreAt L (dir l) ω * df f (dir k) ω) + ε k ω * df f (dir k) ω := by
    funext ω
    rw [E.split, add_mul, add_mul, sum_mul]
    simp only [mul_assoc]
  have i := fun l => (H.df_mul (dir k) (H.score_meas (dir l))).const_mul (J k l)
  rw [e, int_add3 ((H.df_int _).const_mul _) (integrable_finsetSum _ fun l _ => i l)
    (H.df_mul _ ((E.noise_sq k).integrable (by norm_num))), integral_const_mul,
    integral_finsetSum _ fun l _ => i l, first_identity H]
  simp only [integral_const_mul]
  ring

lemma half_sum {T : ι → ι → ℝ} (hJ : ∀ k l, J k l = J l k) :
    ∑ k, ∑ l, J k l * T k l = (∑ k, ∑ l, J k l * (T k l + T l k)) / 2 := by
  have h : ∑ k, ∑ l, J k l * T l k = ∑ k, ∑ l, J k l * T k l := by
    rw [Finset.sum_comm]
    exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by rw [hJ l k]
  simp only [mul_add, sum_add_distrib]
  rw [h]; ring

lemma lead_eq (H : Family P f L S α K G) (E : Estimate P L S δ b J ε) :
    ∑ k, ∫ ω, δ ω k * df f (dir k) ω ∂P
      + (∑ k, ∑ l, ∫ ω, δ ω k * δ ω l * ddf f (dir k) (dir l) ω ∂P) / 2
      = lead P f L δ b J ε := by
  have h1 : ∑ k, ∑ l, J k l * ∫ ω, scoreAt L (dir l) ω * df f (dir k) ω ∂P
      = -(∑ k, ∑ l, J k l * ∫ ω, ddf f (dir k) (dir l) ω ∂P) / 2
        - (∑ k, ∑ l, J k l * beta2 P f L (dir k) (dir l)) / 2 := by
    rw [half_sum (T := fun k l => ∫ ω, scoreAt L (dir l) ω * df f (dir k) ω ∂P) E.symm]
    have : ∀ k l, J k l * (∫ ω, scoreAt L (dir l) ω * df f (dir k) ω ∂P
        + ∫ ω, scoreAt L (dir k) ω * df f (dir l) ω ∂P)
        = -(J k l * ∫ ω, ddf f (dir k) (dir l) ω ∂P) - J k l * beta2 P f L (dir k) (dir l) := by
      intro k l
      have := second_identity H (dir k) (dir l)
      linear_combination J k l * this
    simp only [this, sum_sub_distrib, sum_neg_distrib]
    ring
  have h2 : ∀ k l, ∫ ω, δ ω k * δ ω l * ddf f (dir k) (dir l) ω ∂P
      = b k * b l * ∫ ω, ddf f (dir k) (dir l) ω ∂P + J k l * ∫ ω, ddf f (dir k) (dir l) ω ∂P
        + (∫ ω, ε k ω * ε l ω ∂P) * ∫ ω, ddf f (dir k) (dir l) ω ∂P
        + cov2 P (fun ω => δ ω k * δ ω l) (ddf f (dir k) (dir l)) := by
    intro k l
    rw [cov2, E.second H]; ring
  simp only [first_part H E, h2, sum_add_distrib, h1, sum_neg_distrib, lead]
  ring

/-- Taylor's theorem inside the mean. -/
lemma taylor_mean (H : Family P f L S α K G) (E : Estimate P L S δ b J ε)
    (hF : AEStronglyMeasurable (fun ω => f (δ ω) ω) P) :
    |∫ ω, f (δ ω) ω ∂P - α - (∑ k, ∫ ω, δ ω k * df f (dir k) ω ∂P
      + (∑ k, ∑ l, ∫ ω, δ ω k * δ ω l * ddf f (dir k) (dir l) ω ∂P) / 2)|
      ≤ K / 6 * ∫ ω, ‖δ ω‖ ^ 3 ∂P := by
  have iF : Integrable (fun ω => f (δ ω) ω) P :=
    (integrable_const K).mono' hF (Eventually.of_forall fun ω => H.f_le _ (E.mem ω) ω)
  have i0 := H.f_int H.zero_mem
  have i1 := fun k => H.df_mul (dir k) (E.int k)
  have i2 := fun k l => H.ddf_mul (dir k) (dir l) (E.int2 k l)
  have s1 : Integrable (fun ω => ∑ k, δ ω k * df f (dir k) ω) P :=
    integrable_finsetSum _ fun k _ => i1 k
  have s2 : Integrable (fun ω => ∑ k, ∑ l, δ ω k * δ ω l * ddf f (dir k) (dir l) ω) P :=
    integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => i2 k l
  have h0 : ∫ ω, f 0 ω ∂P = α := by
    have := H.exact 0 H.zero_mem
    simpa [H.L_zero] using this
  have a : ∫ ω, f (δ ω) ω ∂P - α - (∑ k, ∫ ω, δ ω k * df f (dir k) ω ∂P
      + (∑ k, ∑ l, ∫ ω, δ ω k * δ ω l * ddf f (dir k) (dir l) ω ∂P) / 2)
      = ∫ ω, (f (δ ω) ω - f 0 ω - ∑ k, δ ω k * df f (dir k) ω
        - (∑ k, ∑ l, δ ω k * δ ω l * ddf f (dir k) (dir l) ω) / 2) ∂P := by
    have j1 : Integrable (fun ω => f (δ ω) ω - f 0 ω) P := iF.sub i0
    have j2 : Integrable (fun ω => f (δ ω) ω - f 0 ω - ∑ k, δ ω k * df f (dir k) ω) P := j1.sub s1
    rw [integral_sub j2 (s2.div_const 2), integral_sub j1 s1, integral_sub iF i0, h0,
      integral_div, integral_finsetSum _ fun k _ => i1 k,
      integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => i2 k l]
    simp only [integral_finsetSum _ fun l _ => i2 _ l]
    ring
  rw [a, ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (E.cube.const_mul _) (Eventually.of_forall fun ω => ?_)
  have h := taylor_dir H.isOpen H.convex H.zero_mem (H.f_smooth ω) (fun x hx => H.f3_le x hx ω)
    (E.mem ω)
  rw [D1_sum, D2_sum] at h
  rw [Real.norm_eq_abs]
  refine h.trans (le_of_eq (by ring))

/-- **Theorem A3.** The false positive rate of the test that uses the fitted model, with a bound on
what the expansion leaves out. -/
theorem fitted_error (H : Family P f L S α K G) (E : Estimate P L S δ b J ε)
    (hF : AEStronglyMeasurable (fun ω => f (δ ω) ω) P) :
    |∫ ω, f (δ ω) ω ∂P - α - lead P f L δ b J ε| ≤ K / 6 * ∫ ω, ‖δ ω‖ ^ 3 ∂P := by
  rw [← lead_eq H E]; exact taylor_mean H E hF

/-- **Corollary A1, the expansion.** If the test with the model `ϑ₀` has size `α` for maps from every
model nearby, then bias and efficient noise give no error of first order. -/
theorem fitted_error_flat (H : Family P f L S α K G) (E : Estimate P L S δ b J ε)
    (hF : AEStronglyMeasurable (fun ω => f (δ ω) ω) P) (hε : ∀ k ω, ε k ω = 0)
    (hβ : ∀ v ∈ S, beta P f L v = α) :
    |∫ ω, f (δ ω) ω ∂P - α - ((∑ k, ∑ l, b k * b l * ∫ ω, ddf f (dir k) (dir l) ω ∂P) / 2
      + (∑ k, ∑ l, cov2 P (fun ω => δ ω k * δ ω l) (ddf f (dir k) (dir l))) / 2)|
      ≤ K / 6 * ∫ ω, ‖δ ω‖ ^ 3 ∂P := by
  have z1 : ∀ v, beta1 P f L v = 0 ∧ beta2 P f L v v = 0 := by
    intro v
    obtain ⟨r, hr, hv⟩ := H.interval v
    have hw := fun t ht => H.weighted (H.f_meas 0 H.zero_mem) (H.f_le 0 H.zero_mem) hv (t := t) ht
    have zero : ∀ {φ : ℝ → ℝ} {φ' c t : ℝ}, (∀ t, |t| < r → φ t = c) → |t| < r →
        HasDerivAt φ φ' t → φ' = 0 := by
      intro φ φ' c t hφ ht h
      have hU : {t : ℝ | |t| < r} ∈ 𝓝 t := (isOpen_lt continuous_abs continuous_const).mem_nhds ht
      exact h.unique ((hasDerivAt_const t c).congr_of_eventuallyEq
        (Filter.eventually_of_mem hU fun t ht => hφ t ht))
    have h1 : ∀ t : ℝ, |t| < r → ∫ ω, f 0 ω * D1 (fun v => L v ω) (t • v) v ∂P = 0 := fun t ht =>
      zero (fun t ht => hβ _ (hv t ht)) ht (hw t ht).1.2
    have h0 : |(0 : ℝ)| < r := by simpa using hr
    exact ⟨zero (fun t ht => hβ _ (hv t ht)) h0 (H.beta_deriv v).1, zero h1 h0 (H.beta_deriv v).2⟩
  have z2 : ∀ v w, beta2 P f L v w = 0 := by
    intro v w
    have i3 := fun v w => H.f0_mul (H.ddL_int v w)
    have e2 : beta2 P f L v w = (beta2 P f L (v + w) (v + w) - beta2 P f L v v
        - beta2 P f L w w) / 2 := by
      rw [beta2, beta2, beta2, beta2, ← int_sub3 (i3 _ _) (i3 _ _) (i3 _ _)]
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      simp only [H.ddL_polar v w ω]; ring
    rw [e2, (z1 _).2, (z1 _).2, (z1 _).2]; simp
  have h := fitted_error H E hF
  have e : lead P f L δ b J ε = (∑ k, ∑ l, b k * b l * ∫ ω, ddf f (dir k) (dir l) ω ∂P) / 2
      + (∑ k, ∑ l, cov2 P (fun ω => δ ω k * δ ω l) (ddf f (dir k) (dir l))) / 2 := by
    simp [lead, z2, (z1 _).1, hε]
  rwa [e] at h

/-- Equation (A9): the error of the fitted test is minus the mean error of the test with the right
model on maps drawn from the fitted model. What is left is of second order in the bias, a covariance,
and a remainder. -/
theorem mirror_error (H : Family P f L S α K G) (E : Estimate P L S δ b J ε)
    (hF : AEStronglyMeasurable (fun ω => f (δ ω) ω) P) (hε : ∀ k ω, ε k ω = 0) {K' : ℝ}
    (hB : ContDiffOn ℝ 3 (beta P f L) S)
    (hB3 : ∀ x ∈ S, ∀ v, |D3 (beta P f L) x v v v| ≤ K' * ‖v‖ ^ 3)
    (hBm : Integrable (fun ω => beta P f L (δ ω)) P) :
    |(∫ ω, f (δ ω) ω ∂P - α) + (∫ ω, beta P f L (δ ω) ∂P - α)
      - ((∑ k, ∑ l, b k * b l * (∫ ω, ddf f (dir k) (dir l) ω ∂P + beta2 P f L (dir k) (dir l))) / 2
      + (∑ k, ∑ l, cov2 P (fun ω => δ ω k * δ ω l) (ddf f (dir k) (dir l))) / 2)|
      ≤ (K + K') / 6 * ∫ ω, ‖δ ω‖ ^ 3 ∂P := by
  have hB2 : ContDiffOn ℝ 2 (beta P f L) S := hB.of_le (by norm_num)
  have f1 : ∀ v, D1 (beta P f L) 0 v = beta1 P f L v := fun v => by
    have h := line1 H.isOpen hB2 (v := v) (t := 0) (by simpa using H.zero_mem)
    rw [zero_smul] at h
    exact h.unique (H.beta_deriv v).1
  have f2 : ∀ v, D2 (beta P f L) 0 v v = beta2 P f L v v := fun v => by
    obtain ⟨r, hr, hv⟩ := H.interval v
    have h := line2 H.isOpen hB2 (v := v) (t := 0) (by simpa using H.zero_mem)
    rw [zero_smul] at h
    refine h.unique ((H.beta_deriv v).2.congr_of_eventuallyEq ?_)
    have hU : {t : ℝ | |t| < r} ∈ 𝓝 (0 : ℝ) :=
      (isOpen_lt continuous_abs continuous_const).mem_nhds (by simpa)
    exact Filter.eventually_of_mem hU fun t ht =>
      (line1 H.isOpen hB2 (hv t ht)).unique
        (H.weighted (H.f_meas 0 H.zero_mem) (H.f_le 0 H.zero_mem) hv (t := t) ht).1.2
  have i3 := fun v w => H.f0_mul (H.ddL_int v w)
  have f3 : ∀ v w, D2 (beta P f L) 0 v w = beta2 P f L v w := fun v w => by
    rw [polar H.isOpen hB2 H.zero_mem, f2, f2, f2, beta2, beta2, beta2, beta2,
      ← int_sub3 (i3 _ _) (i3 _ _) (i3 _ _)]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [H.ddL_polar v w ω]; ring
  have b0 : beta P f L 0 = α := H.exact 0 H.zero_mem
  have i1 := fun k => (E.int k).mul_const (beta1 P f L (dir k))
  have i2 := fun k l => (E.int2 k l).mul_const (beta2 P f L (dir k) (dir l))
  have s1 : Integrable (fun ω => ∑ k, δ ω k * beta1 P f L (dir k)) P :=
    integrable_finsetSum _ fun k _ => i1 k
  have s2 : Integrable (fun ω => ∑ k, ∑ l, δ ω k * δ ω l * beta2 P f L (dir k) (dir l)) P :=
    integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => i2 k l
  have m1 : ∀ k, ∫ ω, δ ω k ∂P = b k := fun k => by
    have e : (fun ω => δ ω k) = fun ω => b k + ∑ l, J k l * scoreAt L (dir l) ω + ε k ω :=
      funext fun ω => E.split ω k
    rw [e, int_add3 (integrable_const _) ((E.part_sq k).integrable (by norm_num))
      ((E.noise_sq k).integrable (by norm_num)), E.noise_mean,
      integral_finsetSum _ fun m _ => (H.score_meas _).const_mul _]
    simp [integral_const_mul, H.score_mean]
  have t : |∫ ω, beta P f L (δ ω) ∂P - α - (∑ k, b k * beta1 P f L (dir k)
      + (∑ k, ∑ l, (b k * b l + J k l) * beta2 P f L (dir k) (dir l)) / 2)|
      ≤ K' / 6 * ∫ ω, ‖δ ω‖ ^ 3 ∂P := by
    have a : ∫ ω, beta P f L (δ ω) ∂P - α - (∑ k, b k * beta1 P f L (dir k)
        + (∑ k, ∑ l, (b k * b l + J k l) * beta2 P f L (dir k) (dir l)) / 2)
        = ∫ ω, (beta P f L (δ ω) - α - ∑ k, δ ω k * beta1 P f L (dir k)
          - (∑ k, ∑ l, δ ω k * δ ω l * beta2 P f L (dir k) (dir l)) / 2) ∂P := by
      have j1 : Integrable (fun ω => beta P f L (δ ω) - α) P := hBm.sub (integrable_const _)
      have j2 : Integrable (fun ω => beta P f L (δ ω) - α - ∑ k, δ ω k * beta1 P f L (dir k)) P :=
        j1.sub s1
      rw [integral_sub j2 (s2.div_const 2), integral_sub j1 s1, integral_sub hBm (integrable_const _),
        integral_div, integral_finsetSum _ fun k _ => i1 k,
        integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => i2 k l]
      simp only [integral_finsetSum _ fun l _ => i2 _ l, integral_mul_const, m1, E.second H, hε]
      simp; ring
    rw [a, ← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (E.cube.const_mul _) (Eventually.of_forall fun ω => ?_)
    have h := taylor_dir H.isOpen H.convex H.zero_mem hB hB3 (E.mem ω)
    rw [D1_sum, D2_sum, b0] at h
    simp only [f1, f3] at h
    rw [Real.norm_eq_abs]
    exact h.trans (le_of_eq (by ring))
  have h := fitted_error H E hF
  have e : lead P f L δ b J ε = -∑ k, b k * beta1 P f L (dir k)
      - (∑ k, ∑ l, J k l * beta2 P f L (dir k) (dir l)) / 2
      + (∑ k, ∑ l, b k * b l * ∫ ω, ddf f (dir k) (dir l) ω ∂P) / 2
      + (∑ k, ∑ l, cov2 P (fun ω => δ ω k * δ ω l) (ddf f (dir k) (dir l))) / 2 := by
    simp [lead, hε]
  rw [e] at h
  have q := (abs_add_le _ _).trans (add_le_add h t)
  have w1 : ∑ k, ∑ l, b k * b l * (∫ ω, ddf f (dir k) (dir l) ω ∂P + beta2 P f L (dir k) (dir l))
      = ∑ k, ∑ l, b k * b l * ∫ ω, ddf f (dir k) (dir l) ω ∂P
        + ∑ k, ∑ l, b k * b l * beta2 P f L (dir k) (dir l) := by
    simp only [mul_add, sum_add_distrib]
  have w2 : ∑ k, ∑ l, (b k * b l + J k l) * beta2 P f L (dir k) (dir l)
      = ∑ k, ∑ l, b k * b l * beta2 P f L (dir k) (dir l)
        + ∑ k, ∑ l, J k l * beta2 P f L (dir k) (dir l) := by
    simp only [add_mul, sum_add_distrib]
  rw [w2] at q
  rw [w1]
  refine le_trans (le_of_eq ?_) (q.trans (le_of_eq (by ring)))
  congr 1; ring

/-- **Corollary A2.** The model is fitted to another map, so `δ` does not depend on `y`. -/
theorem external_error {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    (H : Family P f L S α K G) {d : Ω' → EuclideanSpace ℝ ι} (hd : ∀ ω', d ω' ∈ S)
    (hd2 : ∀ k, MemLp (fun ω' => d ω' k) 2 P') (hd3 : Integrable (fun ω' => ‖d ω'‖ ^ 3) P')
    (hF : AEStronglyMeasurable (fun ω' => ∫ ω, f (d ω') ω ∂P) P') :
    |∫ ω', ∫ ω, f (d ω') ω ∂P ∂P' - α - (-∑ k, (∫ ω', d ω' k ∂P') * beta1 P f L (dir k)
      + (∑ k, ∑ l, (∫ ω', d ω' k * d ω' l ∂P') * ∫ ω, ddf f (dir k) (dir l) ω ∂P) / 2)|
      ≤ K / 6 * ∫ ω', ‖d ω'‖ ^ 3 ∂P' := by
  have h0 : ∫ ω, f 0 ω ∂P = α := by
    have := H.exact 0 H.zero_mem
    simpa [H.L_zero] using this
  have pt : ∀ ω', |∫ ω, f (d ω') ω ∂P - α - (-∑ k, d ω' k * beta1 P f L (dir k))
      - (∑ k, ∑ l, d ω' k * d ω' l * ∫ ω, ddf f (dir k) (dir l) ω ∂P) / 2| ≤ K / 6 * ‖d ω'‖ ^ 3 := by
    intro ω'
    have i1 := fun k => (H.df_int (dir k)).const_mul (d ω' k)
    have i2 := fun k l => (H.ddf_int (dir k) (dir l)).const_mul (d ω' k * d ω' l)
    have s1 : Integrable (fun ω => ∑ k, d ω' k * df f (dir k) ω) P :=
      integrable_finsetSum _ fun k _ => i1 k
    have s2 : Integrable (fun ω => ∑ k, ∑ l, d ω' k * d ω' l * ddf f (dir k) (dir l) ω) P :=
      integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => i2 k l
    have iF := H.f_int (hd ω')
    have i0 := H.f_int H.zero_mem
    have j1 : Integrable (fun ω => f (d ω') ω - f 0 ω) P := iF.sub i0
    have j2 : Integrable (fun ω => f (d ω') ω - f 0 ω - ∑ k, d ω' k * df f (dir k) ω) P := j1.sub s1
    have a : ∫ ω, f (d ω') ω ∂P - α - (-∑ k, d ω' k * beta1 P f L (dir k))
        - (∑ k, ∑ l, d ω' k * d ω' l * ∫ ω, ddf f (dir k) (dir l) ω ∂P) / 2
        = ∫ ω, (f (d ω') ω - f 0 ω - ∑ k, d ω' k * df f (dir k) ω
          - (∑ k, ∑ l, d ω' k * d ω' l * ddf f (dir k) (dir l) ω) / 2) ∂P := by
      rw [integral_sub j2 (s2.div_const 2), integral_sub j1 s1, integral_sub iF i0, h0,
        integral_div, integral_finsetSum _ fun k _ => i1 k,
        integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => i2 k l]
      simp only [integral_finsetSum _ fun l _ => i2 _ l, integral_const_mul, first_identity H]
      simp
    rw [a, ← Real.norm_eq_abs]
    have c := norm_integral_le_of_norm_le (μ := P) (integrable_const (K / 6 * ‖d ω'‖ ^ 3))
      (f := fun ω => f (d ω') ω - f 0 ω - ∑ k, d ω' k * df f (dir k) ω
          - (∑ k, ∑ l, d ω' k * d ω' l * ddf f (dir k) (dir l) ω) / 2)
      (Eventually.of_forall fun ω => by
        have h := taylor_dir H.isOpen H.convex H.zero_mem (H.f_smooth ω)
          (fun x hx => H.f3_le x hx ω) (hd ω')
        rw [D1_sum, D2_sum] at h
        rw [Real.norm_eq_abs]
        exact h.trans (le_of_eq (by ring)))
    simpa using c
  have iF : Integrable (fun ω' => ∫ ω, f (d ω') ω ∂P) P' := by
    refine (integrable_const K).mono' hF (Eventually.of_forall fun ω' => ?_)
    have c := norm_integral_le_of_norm_le (μ := P) (f := f (d ω')) (integrable_const K)
      (Eventually.of_forall (H.f_le _ (hd ω')))
    simpa using c
  have i1 := fun k => ((hd2 k).integrable (by norm_num)).mul_const (beta1 P f L (dir k))
  have i2 : ∀ k l, Integrable (fun ω' => d ω' k * d ω' l * ∫ ω, ddf f (dir k) (dir l) ω ∂P) P' :=
    fun k l => ((hd2 k).integrable_mul (hd2 l)).mul_const _
  have s1 : Integrable (fun ω' => -∑ k, d ω' k * beta1 P f L (dir k)) P' :=
    (integrable_finsetSum _ fun k _ => i1 k).neg
  have s2 : Integrable (fun ω' => ∑ k, ∑ l, d ω' k * d ω' l * ∫ ω, ddf f (dir k) (dir l) ω ∂P) P' :=
    integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => i2 k l
  have j1 : Integrable (fun ω' => ∫ ω, f (d ω') ω ∂P - α) P' := iF.sub (integrable_const _)
  have j2 : Integrable (fun ω' => ∫ ω, f (d ω') ω ∂P - α
      - (-∑ k, d ω' k * beta1 P f L (dir k))) P' := j1.sub s1
  have a : ∫ ω', ∫ ω, f (d ω') ω ∂P ∂P' - α - (-∑ k, (∫ ω', d ω' k ∂P') * beta1 P f L (dir k)
      + (∑ k, ∑ l, (∫ ω', d ω' k * d ω' l ∂P') * ∫ ω, ddf f (dir k) (dir l) ω ∂P) / 2)
      = ∫ ω', (∫ ω, f (d ω') ω ∂P - α - (-∑ k, d ω' k * beta1 P f L (dir k))
        - (∑ k, ∑ l, d ω' k * d ω' l * ∫ ω, ddf f (dir k) (dir l) ω ∂P) / 2) ∂P' := by
    rw [integral_sub j2 (s2.div_const 2), integral_sub j1 s1, integral_sub iF (integrable_const _),
      integral_div, integral_neg, integral_finsetSum _ fun k _ => i1 k,
      integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => i2 k l]
    have q : ∀ k l, ∫ ω', d ω' k * d ω' l * ∫ ω, ddf f (dir k) (dir l) ω ∂P ∂P'
        = (∫ ω', d ω' k * d ω' l ∂P') * ∫ ω, ddf f (dir k) (dir l) ω ∂P := fun k l =>
      integral_mul_const _ _
    have q' : ∀ k, ∑ l, ∫ ω', d ω' k * d ω' l * ∫ ω, ddf f (dir k) (dir l) ω ∂P ∂P'
        = ∫ ω', ∑ l, d ω' k * d ω' l * ∫ ω, ddf f (dir k) (dir l) ω ∂P ∂P' := fun k =>
      (integral_finsetSum _ fun l _ => i2 k l).symm
    simp only [← q', q, integral_mul_const]
    simp; ring
  rw [a, ← integral_const_mul, ← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le (hd3.const_mul _) (Eventually.of_forall pt)

end Expansion

/-! ### When `beta` is flat -/

section Flat

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {n : κ → ℕ}

/-- `|⟨u, w⟩|`, divided by a length `1 / c u` of the map. -/
noncomputable def absStat (c : Plain n → ℝ) (u w : Plain n) : ℝ := |ip (n := n) u w| * c u

/-- **Corollary A1.** Let `w` be homogeneous, and let rotation keep the length of the map. Then the
test that rotates `y` has size `α` whatever the law of `u`, so `beta` does not change with the
model. Use `c = 1` for `|⟨y, z⟩|`. -/
theorem beta_flat (P Q : Measure (Plain n)) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hQ : Homogeneous (Rotations n) Q) (M : ℕ) {c : Plain n → ℝ} (hc : Measurable c)
    (hinv : ∀ (R : Rotations n) (u : Plain n), c (R • u) = c u)
    (hP : ∀ᵐ p ∂P.prod Q, c p.1 ≠ 0 ∧ ∃ j, 2 ≤ n j ∧ p.1 j ≠ 0 ∧ p.2 j ≠ 0)
    {α : ℝ} {k : ℕ} (hα : α * (M + 1) = k) (hk : k ≤ M + 1) :
    ((P.prod (Measure.pi fun _ : Fin M => rotLaw n)).prod Q)
      {ω | pval (fun i => absStat c (collect ω.1.1 ω.1.2 i) ω.2) 0 ≤ α} = ENNReal.ofReal α := by
  have hsw : ∀ (R : Rotations n) (u w : Plain n),
      absStat c (R • u) w = absStat c u (R⁻¹ • w) := by
    intro R u w
    rw [absStat, absStat, hinv]
    congr 2
    rw [smul_plain, smul_plain]
    exact ip_rot_left R u w
  refine either_map_size (G := Rotations n) (X := Plain n) (Z := Plain n) (rotLaw n) P Q
    (Or.inr hQ) M (T := absStat c) ?_ hsw ?_ hα hk
  · exact (continuous_abs.measurable.comp measurable_ip).mul (hc.comp measurable_fst)
  · filter_upwards [hP] with p ⟨hp, j, hj, h1, h2⟩ x
    have e : {R : Rotations n | absStat c (R • p.1) p.2 = x}
        ⊆ {R | ip (rot R p.1) p.2 = x / c p.1} ∪ {R | ip (rot R p.1) p.2 = -(x / c p.1)} := by
      intro R hR
      have hR' : |ip (n := n) (R • p.1) p.2| * c (R • p.1) = x := hR
      rw [hinv, ← eq_div_iff hp, smul_plain] at hR'
      rcases abs_choice (ip (n := n) (rot R p.1) p.2) with h | h
      · left; rw [h] at hR'; exact hR'
      · right; rw [h] at hR'
        change ip (rot R p.1) p.2 = _
        linarith
    exact measure_mono_null e (measure_union_null (ip_no_atoms _ _ hj h1 h2 _)
      (ip_no_atoms _ _ hj h1 h2 _))

end Flat

end Eigenstrapping
