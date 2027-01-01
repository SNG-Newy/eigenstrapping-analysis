import EigenstrappingTheory.Variance

/-!
# Bartlett's formula

Corollary 2. For two independent maps, the variance of their inner product over `N` locations is the
sum, over all pairs of locations, of the product of the two autocorrelations. The mean variance of
the surrogates differs from it by the gap in Theorem 3.

* `observed_mean_eq_zero` : under the null hypothesis the observed statistic has mean zero.
  `null_mean` is the same statement for the surrogates.
* `bartlett` : the variance as a sum over pairs of locations.
* `bartlett_gap`, `bartlett_homogeneous` : comparison with the surrogates.
* `bartlett_stationary` : the form for a stationary series, where the autocorrelation depends only
  on the lag.
-/

open MeasureTheory Measure Matrix Finset

namespace Eigenstrapping

section Bartlett

variable {κ : Type*} [Fintype κ] {n : κ → ℕ} {L : Type*} [Fintype L]

/-- Values of a map at the locations `L`. The columns of `Ψ` are the modes, each divided by the
scaling applied to its coefficient. -/
def values (Ψ : Matrix L (Idx n) ℝ) (u : Vec n) (i : L) : ℝ := ∑ a : Idx n, Ψ i a * u a.1 a.2

/-- Second moment of the values of a map at two locations. -/
noncomputable def pairMoment (P : Measure (Vec n)) (Ψ : Matrix L (Idx n) ℝ) (i k : L) : ℝ :=
  ∫ u, values Ψ u i * values Ψ u k ∂P

/-- The inner product of two maps is the sum over locations. With orthonormal modes `V`, take
`Ψ = V D^(-s/2)` and `Φ = V D^(s/2)`; then `Ψᵀ Φ = 1` for every exponent `s`. -/
lemma ip_eq_sum_values [DecidableEq κ] {Ψ Φ : Matrix L (Idx n) ℝ} (h : Ψᵀ * Φ = 1)
    (u w : Vec n) : ip u w = ∑ i, values Ψ u i * values Φ w i := by
  have e : ∀ a b : Idx n, ∑ i, Ψ i a * Φ i b = (1 : Matrix (Idx n) (Idx n) ℝ) a b := by
    intro a b
    rw [← h, Matrix.mul_apply]
    rfl
  symm
  calc ∑ i, values Ψ u i * values Φ w i
      = ∑ i, ∑ a : Idx n, ∑ b : Idx n, (u a.1 a.2 * w b.1 b.2) * (Ψ i a * Φ i b) := by
        refine sum_congr rfl fun i _ => ?_
        rw [values, values, sum_mul_sum]
        exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
    _ = ∑ a : Idx n, ∑ b : Idx n, (u a.1 a.2 * w b.1 b.2) * ∑ i, Ψ i a * Φ i b := by
        refine sum_comm.trans (sum_congr rfl fun a _ => ?_)
        exact sum_comm.trans (sum_congr rfl fun b _ => (mul_sum _ _ _).symm)
    _ = ip u w := by
        rw [ip_eq]
        refine sum_congr rfl fun a _ => ?_
        rw [sum_eq_single a]
        · rw [e, Matrix.one_apply_eq, mul_one]
        · intro b _ hb
          rw [e, Matrix.one_apply_ne hb.symm, mul_zero]
        · simp

omit [Fintype L] in
lemma integrable_values {P : Measure (Vec n)} (hP : FiniteSecond P) (Ψ : Matrix L (Idx n) ℝ)
    (i k : L) : Integrable (fun u => values Ψ u i * values Ψ u k) P := by
  have e : (fun u : Vec n => values Ψ u i * values Ψ u k)
      = fun u => ∑ a : Idx n, ∑ b : Idx n, (Ψ i a * Ψ k b) * (u a.1 a.2 * u b.1 b.2) := by
    funext u
    rw [values, values, sum_mul_sum]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  rw [e]
  exact integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
    (hP a b).const_mul _

variable {P Q : Measure (Vec n)} [SFinite P] [SFinite Q]

/-- **Corollary 2, mean.** If the maps are independent and one has mean zero, the observed statistic
has mean zero. -/
theorem observed_mean_eq_zero (hP : ∀ a : Idx n, Integrable (fun u : Vec n => u a.1 a.2) P)
    (hQ : ∀ a : Idx n, Integrable (fun w : Vec n => w a.1 a.2) Q)
    (h0 : ∀ a : Idx n, ∫ u : Vec n, u a.1 a.2 ∂P = 0) :
    ∫ p, ip p.1 p.2 ∂(P.prod Q) = 0 := by
  simp only [ip_eq]
  rw [integral_finsetSum _ fun a _ => (hP a).mul_prod (hQ a)]
  refine sum_eq_zero fun a _ => ?_
  have h := integral_prod_mul (μ := P) (ν := Q) (fun u : Vec n => u a.1 a.2)
    (fun w : Vec n => w a.1 a.2)
  rw [h, h0 a, zero_mul]

variable [DecidableEq κ] {Ψ Φ : Matrix L (Idx n) ℝ}

/-- The variance of the inner product, before dividing by the variances of the maps. -/
lemma bartlett_sum (hP : FiniteSecond P) (hQ : FiniteSecond Q) (h : Ψᵀ * Φ = 1) :
    ∫ p, ip p.1 p.2 ^ 2 ∂(P.prod Q) = ∑ i, ∑ k, pairMoment P Ψ i k * pairMoment Q Φ i k := by
  have e : ∀ p : Vec n × Vec n, ip p.1 p.2 ^ 2 = ∑ i, ∑ k,
      (values Ψ p.1 i * values Ψ p.1 k) * (values Φ p.2 i * values Φ p.2 k) := by
    intro p
    rw [ip_eq_sum_values h, sq, sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring
  have hi : ∀ i k, Integrable (fun p : Vec n × Vec n =>
      (values Ψ p.1 i * values Ψ p.1 k) * (values Φ p.2 i * values Φ p.2 k)) (P.prod Q) :=
    fun i k => (integrable_values hP Ψ i k).mul_prod (integrable_values hQ Φ i k)
  simp only [e]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => hi i k]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun k _ => hi i k]
  refine sum_congr rfl fun k _ => ?_
  exact integral_prod_mul (fun u : Vec n => values Ψ u i * values Ψ u k)
    (fun w : Vec n => values Φ w i * values Φ w k)

variable {σy σz : ℝ} {ry rz : L → L → ℝ}

/-- **Corollary 2, Bartlett's formula.** Let two independent maps have constant variances `σy²` and
`σz²` and autocorrelations `ry` and `rz`. Then `⟨y, z⟩ / (N σy σz)` has variance
`N⁻² ∑ᵢ ∑ₖ ry(i,k) rz(i,k)`. -/
theorem bartlett (hP : FiniteSecond P) (hQ : FiniteSecond Q) (h : Ψᵀ * Φ = 1)
    (hy : ∀ i k, pairMoment P Ψ i k = σy ^ 2 * ry i k)
    (hz : ∀ i k, pairMoment Q Φ i k = σz ^ 2 * rz i k) (hσy : σy ≠ 0) (hσz : σz ≠ 0) :
    ∫ p, (ip p.1 p.2 / (Fintype.card L * σy * σz)) ^ 2 ∂(P.prod Q)
      = (∑ i, ∑ k, ry i k * rz i k) / (Fintype.card L : ℝ) ^ 2 := by
  have hs : ∑ i, ∑ k, pairMoment P Ψ i k * pairMoment Q Φ i k
      = (σy ^ 2 * σz ^ 2) * ∑ i, ∑ k, ry i k * rz i k := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun k _ => by rw [hy, hz]; ring
  simp only [div_pow]
  rw [integral_div, bartlett_sum hP hQ h, hs,
    show ((Fintype.card L : ℝ) * σy * σz) ^ 2 = (σy ^ 2 * σz ^ 2) * (Fintype.card L : ℝ) ^ 2 by ring]
  exact mul_div_mul_left _ _ (mul_ne_zero (pow_ne_zero 2 hσy) (pow_ne_zero 2 hσz))

/-- **Corollary 2, surrogates.** Bartlett's variance minus the mean variance of the surrogates is the
gap in Theorem 3, on the scale of a correlation. -/
theorem bartlett_gap (hP : FiniteSecond P) (hQ : FiniteSecond Q) (h : Ψᵀ * Φ = 1)
    (hy : ∀ i k, pairMoment P Ψ i k = σy ^ 2 * ry i k)
    (hz : ∀ i k, pairMoment Q Φ i k = σz ^ 2 * rz i k) (hσy : σy ≠ 0) (hσz : σz ≠ 0) :
    (∑ i, ∑ k, ry i k * rz i k) / (Fintype.card L : ℝ) ^ 2
        - ∫ p, ∫ R, (ip (rot R p.1) p.2 / (Fintype.card L * σy * σz)) ^ 2
            ∂(rotLaw n) ∂(P.prod Q)
      = frob (secondMoment P - homPart (secondMoment P))
          (secondMoment Q - homPart (secondMoment Q)) / (Fintype.card L * σy * σz) ^ 2 := by
  rw [← bartlett hP hQ h hy hz hσy hσz]
  simp only [div_pow, integral_div]
  rw [← sub_div, variance_gap hP hQ]

/-- **Corollary 2, one homogeneous map.** If either map has equal variance and no correlation within
groups, the mean variance of the surrogates is Bartlett's. -/
theorem bartlett_homogeneous (hP : FiniteSecond P) (hQ : FiniteSecond Q) (h : Ψᵀ * Φ = 1)
    (hy : ∀ i k, pairMoment P Ψ i k = σy ^ 2 * ry i k)
    (hz : ∀ i k, pairMoment Q Φ i k = σz ^ 2 * rz i k) (hσy : σy ≠ 0) (hσz : σz ≠ 0)
    (hom : secondMoment P = homPart (secondMoment P)
      ∨ secondMoment Q = homPart (secondMoment Q)) :
    ∫ p, ∫ R, (ip (rot R p.1) p.2 / (Fintype.card L * σy * σz)) ^ 2 ∂(rotLaw n) ∂(P.prod Q)
      = (∑ i, ∑ k, ry i k * rz i k) / (Fintype.card L : ℝ) ^ 2 := by
  rw [← bartlett hP hQ h hy hz hσy hσz]
  simp only [div_pow, integral_div]
  rw [variance_gap_eq_zero hP hQ hom]

end Bartlett

/-! ### Stationary series -/

/-- Distance between two positions in a series. -/
def lag (i k : ℕ) : ℕ := ((i : ℤ) - k).natAbs

/-- The sum over all pairs of `N` equally spaced points of a function of their lag. -/
lemma sum_lag (f : ℕ → ℝ) (N : ℕ) :
    ∑ i ∈ range N, ∑ k ∈ range N, f (lag i k)
      = N * f 0 + 2 * ∑ d ∈ Ico 1 N, ((N : ℝ) - d) * f d := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hside : ∑ i ∈ range N, f (lag i N) = ∑ d ∈ Ico 1 (N + 1), f d := by
      rw [← sum_range_reflect, sum_Ico_eq_sum_range]
      refine sum_congr (by simp) fun j hj => ?_
      have hj' : j < N := mem_range.mp hj
      congr 1
      unfold lag
      omega
    have hsymm : ∑ k ∈ range N, f (lag N k) = ∑ i ∈ range N, f (lag i N) :=
      sum_congr rfl fun k _ => by congr 1; unfold lag; omega
    have hlast : ∑ d ∈ Ico 1 (N + 1), ((N : ℝ) - d) * f d = ∑ d ∈ Ico 1 N, ((N : ℝ) - d) * f d := by
      rcases Nat.eq_zero_or_pos N with h | h
      · subst h; simp
      · rw [sum_Ico_succ_top h]; simp
    have hsplit : ∑ d ∈ Ico 1 (N + 1), (((N + 1 : ℕ) : ℝ) - d) * f d
        = ∑ d ∈ Ico 1 (N + 1), ((N : ℝ) - d) * f d + ∑ d ∈ Ico 1 (N + 1), f d := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun d _ => by push_cast; ring
    rw [sum_range_succ]
    simp only [sum_range_succ _ N]
    rw [sum_add_distrib, ih, hsymm, hside, hsplit, hlast, show lag N N = 0 by simp [lag]]
    push_cast
    ring

/-- **Corollary 2, stationary series.** If the two autocorrelations depend only on the lag, the sum
over pairs is `N + 2 ∑ (N - d) ry(d) rz(d)`, the form for two time series. -/
theorem bartlett_stationary (N : ℕ) (ry rz : ℕ → ℝ) (hy : ry 0 = 1) (hz : rz 0 = 1) :
    ∑ i : Fin N, ∑ k : Fin N, ry (lag i k) * rz (lag i k)
      = N + 2 * ∑ d ∈ Ico 1 N, ((N : ℝ) - d) * (ry d * rz d) := by
  have h := sum_lag (fun d => ry d * rz d) N
  simp only [hy, hz, mul_one] at h
  rw [← h, ← Fin.sum_univ_eq_sum_range
    (fun i => ∑ k ∈ range N, ry (lag i k) * rz (lag i k))]
  exact sum_congr rfl fun i _ =>
    Fin.sum_univ_eq_sum_range (fun k => ry (lag i k) * rz (lag i k)) N

end Eigenstrapping
