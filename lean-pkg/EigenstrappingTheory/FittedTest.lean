import EigenstrappingTheory.Corollaries

/-!
# A valid test when the model is not known

Each candidate model `θ` has its own coordinates and its own rotations. It gives two p-values for
the same map: `h θ` from a check of the model, and `p θ` from the test of interest. `pStar` is the
largest `p θ` over the models that pass their check, plus the level `γ` of the check.

* `pStar_valid` : if the check and the test are valid for one model, `pStar` is valid.
* `unknown_model_valid` : Theorem 12, for any family of groups acting on maps.
* `unknown_model_eigenstrapping` : Theorem 12 for eigenstrapping, with a linear or nonlinear change
  of coordinates `c θ` for each model.
* `pStar_max_valid` : the larger of two such p-values, one for each map.

The set of models can be infinite, and the draws used for different models can be dependent.
-/

open MeasureTheory Measure Finset
open scoped ENNReal

namespace Eigenstrapping

section PStar

variable {Θ : Type*}

/-- The largest p-value over the models whose check gives more than `γ`, plus `γ`. It is `1` if no
model passes. -/
noncomputable def pStar (γ : ℝ) (h p : Θ → ℝ) : ℝ := by
  classical exact if ∃ θ, γ < h θ then γ + sSup (p '' {θ | γ < h θ}) else 1

lemma le_pStar {γ : ℝ} {h p : Θ → ℝ} (hp : ∀ θ, p θ ≤ 1) {θ : Θ} (hθ : γ < h θ) :
    γ + p θ ≤ pStar γ h p := by
  have hb : BddAbove (p '' {θ | γ < h θ}) := ⟨1, by rintro _ ⟨t, _, rfl⟩; exact hp t⟩
  rw [pStar, ite_eq_left ⟨θ, hθ⟩]
  exact add_le_add le_rfl (le_csSup hb ⟨θ, hθ, rfl⟩)

/-- If one model has a valid check and a valid test, `pStar` is valid. -/
theorem pStar_valid {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {γ α : ℝ} (hγ : 0 ≤ γ)
    (hα : γ ≤ α) (h p : Θ → Ω → ℝ) (hp : ∀ θ ω, p θ ω ≤ 1) (θ₀ : Θ)
    (h₀ : P {ω | h θ₀ ω ≤ γ} ≤ ENNReal.ofReal γ)
    (p₀ : P {ω | p θ₀ ω ≤ α - γ} ≤ ENNReal.ofReal (α - γ)) :
    P {ω | pStar γ (fun θ => h θ ω) (fun θ => p θ ω) ≤ α} ≤ ENNReal.ofReal α := by
  have hsub : {ω | pStar γ (fun θ => h θ ω) (fun θ => p θ ω) ≤ α}
      ⊆ {ω | h θ₀ ω ≤ γ} ∪ {ω | p θ₀ ω ≤ α - γ} := by
    intro ω hω
    change pStar γ (fun θ => h θ ω) (fun θ => p θ ω) ≤ α at hω
    by_cases hc : h θ₀ ω ≤ γ
    · exact Or.inl hc
    · have h1 := le_pStar (p := fun θ => p θ ω) (fun θ => hp θ ω) (h := fun θ => h θ ω)
        (not_le.mp hc)
      refine Or.inr ?_
      change p θ₀ ω ≤ α - γ
      linarith
  calc _ ≤ P ({ω | h θ₀ ω ≤ γ} ∪ {ω | p θ₀ ω ≤ α - γ}) := measure_mono hsub
    _ ≤ P {ω | h θ₀ ω ≤ γ} + P {ω | p θ₀ ω ≤ α - γ} := measure_union_le _ _
    _ ≤ ENNReal.ofReal γ + ENNReal.ofReal (α - γ) := add_le_add h₀ p₀
    _ = ENNReal.ofReal α := by rw [← ENNReal.ofReal_add hγ (by linarith)]; congr 1; ring

/-- The larger of two p-values is valid if either one is. -/
theorem pStar_max_valid {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {α : ℝ} (p q : Ω → ℝ)
    (h : P {ω | p ω ≤ α} ≤ ENNReal.ofReal α ∨ P {ω | q ω ≤ α} ≤ ENNReal.ofReal α) :
    P {ω | max (p ω) (q ω) ≤ α} ≤ ENNReal.ofReal α := by
  rcases h with h | h
  · exact (measure_mono (Set.ofPred_subset_ofPred.mpr fun ω hω => (max_le_iff.mp hω).1)).trans h
  · exact (measure_mono (Set.ofPred_subset_ofPred.mpr fun ω hω => (max_le_iff.mp hω).2)).trans h

lemma pval_le_one {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ) (j : ι) : pval f j ≤ 1 := by
  classical
  have hc : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  rw [pval, div_le_one hc]
  unfold rank
  exact_mod_cast card_filter_le _ _

end PStar

/-! ### Theorem 12 -/

section Groups

variable {Ω Θ X Z : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Z]
  {G : Θ → Type*} [∀ θ, Group (G θ)] [∀ θ, MeasurableSpace (G θ)] [∀ θ, MeasurableMul₂ (G θ)]
  [∀ θ, MeasurableInv (G θ)] [∀ θ, MulAction (G θ) X] [∀ θ, MeasurableSMul₂ (G θ) X]

/-- **Theorem 12, for any family of groups.** `Y` is the observed map, `Z` the second map, and
`r θ` holds the draws used with model `θ`. If the law of the map is unchanged by the rotations of
one model `θ₀` in the family, and `Z` and the draws for `θ₀` are independent of it, then `pStar`
is valid. The statistic `S θ` of the check can use the whole collection of maps. A constant `z` gives
the bound for a fixed second map, which is the conditional statement in the paper. -/
theorem unknown_model_valid (P : Measure Ω) (Y : Ω → X) (z : Ω → Z) {M M' : ℕ}
    (r : ∀ θ, Ω → Fin M → G θ) (r' : ∀ θ, Ω → Fin M' → G θ) (θ₀ : Θ) (μ : Measure (G θ₀))
    [IsProbabilityMeasure μ] [μ.IsMulRightInvariant] (ν : Measure X) [IsProbabilityMeasure ν]
    (κ : Measure Z) [IsProbabilityMeasure κ] (hν : Homogeneous (G θ₀) ν)
    (hP : MeasurePreserving (fun ω => ((Y ω, r θ₀ ω), z ω)) P
      ((ν.prod (Measure.pi fun _ : Fin M => μ)).prod κ))
    (hP' : MeasurePreserving (fun ω => (Y ω, r' θ₀ ω)) P
      (ν.prod (Measure.pi fun _ : Fin M' => μ)))
    {S : ∀ _ : Θ, (Fin (M' + 1) → X) → Fin (M' + 1) → ℝ}
    (hS : ∀ i, Measurable fun s => S θ₀ s i) (hS' : Equivariant (S θ₀))
    {T : Θ → X → Z → ℝ} (hT : Measurable (Function.uncurry (T θ₀)))
    {γ α : ℝ} (hγ : 0 ≤ γ) (hα : γ ≤ α) :
    P {ω | pStar γ (fun θ => pval (S θ (collect (Y ω) (r' θ ω))) 0)
        (fun θ => pval (fun i => T θ (collect (Y ω) (r θ ω) i) (z ω)) 0) ≤ α}
      ≤ ENNReal.ofReal α := by
  refine pStar_valid P hγ hα (fun θ ω => pval (S θ (collect (Y ω) (r' θ ω))) 0)
    (fun θ ω => pval (fun i => T θ (collect (Y ω) (r θ ω) i) (z ω)) 0)
    (fun θ ω => pval_le_one _ _) θ₀ ?_ ?_
  · have h := exact_of_homogeneous' μ ν hν M' hS hS' hγ
    have hm : MeasurableSet {s : Fin (M' + 1) → X | pval (S θ₀ s) 0 ≤ γ} := by
      simp only [pval_le_iff _ _ hγ]
      exact measurableSet_le (measurable_rank hS 0) measurable_const
    rw [joint, map_apply measurable_collect hm, ← hP'.map_eq,
      map_apply hP'.measurable (measurable_collect hm)] at h
    exact h
  · have h := exact_random (W := Unit) μ ν (κ.prod (Measure.dirac ())) hν M hT (sub_nonneg.mpr hα)
    have hm := measurableSet_pval_left (G := G θ₀) (M := M) (W := Unit) hT (sub_nonneg.mpr hα)
    have e : MeasurePreserving (fun ω => ((Y ω, r θ₀ ω), (z ω, ()))) P
        ((ν.prod (Measure.pi fun _ : Fin M => μ)).prod (κ.prod (Measure.dirac ()))) := by
      have e1 : MeasurePreserving (fun x : Z => (x, ())) κ (κ.prod (Measure.dirac ())) :=
        ⟨by fun_prop, (Measure.prod_dirac ()).symm⟩
      exact ((MeasurePreserving.id _).prod e1).comp hP
    rw [← e.map_eq, map_apply e.measurable hm] at h
    exact h

end Groups

section Eigen

variable {Ω Θ X Z : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Z]
  {κ : Θ → Type*} [∀ θ, Fintype (κ θ)] {n : ∀ θ, κ θ → ℕ}

/-- The surrogate of `y` in coordinates `c`: transform, rotate within groups, transform back. -/
noncomputable def surrogateIn {κ : Type*} {n : κ → ℕ} (c : X ≃ᵐ Vec n) (R : Rotations n) (y : X) :
    X := c.symm (rot R (c y))

/-- The observed map in position `0`, followed by its surrogates in coordinates `c`. -/
noncomputable def collectIn {κ : Type*} {n : κ → ℕ} (c : X ≃ᵐ Vec n) {M : ℕ} (y : X)
    (R : Fin M → Rotations n) : Fin (M + 1) → X := Fin.cons y fun m => surrogateIn c (R m) y

lemma rot_one {κ : Type*} {n : κ → ℕ} (u : Vec n) : rot 1 u = u := by
  funext j
  change (1 : Matrix (Fin (n j)) (Fin (n j)) ℝ).mulVec (u j) = u j
  rw [Matrix.one_mulVec]

lemma rot_mul {κ : Type*} {n : κ → ℕ} (R Q : Rotations n) (u : Vec n) :
    rot (R * Q) u = rot R (rot Q u) := by
  funext j
  change (mat (R j).1 * mat (Q j).1).mulVec (u j) = (mat (R j).1).mulVec ((mat (Q j).1).mulVec (u j))
  rw [Matrix.mulVec_mulVec]

lemma measurable_rot_pair {κ : Type*} [Countable κ] {n : κ → ℕ} :
    Measurable fun p : Rotations n × Vec n => rot p.1 p.2 := by
  have h : Measurable fun p : Rotations n × Plain n => p.1 • p.2 := measurable_smul
  have e : (fun p : Rotations n × Plain n => p.1 • p.2) = fun p => rot p.1 p.2 :=
    funext fun p => smul_plain p.1 p.2
  rw [e] at h
  exact h

/-- **Theorem 12 for eigenstrapping.** Model `θ` takes a map to its scaled coefficients `c θ y`,
with groups of size `n θ`. In the paper `c θ y = D_θ^(s/2) Ψ_θᵀ (y / τ_θ)`. If the coefficients are
rotationally invariant within groups for one model in the family, and `z` is independent of `y`,
then `pStar` is valid, for any `s`, any positive `τ`, any statistics and any number of surrogates.
Nothing is assumed about the other models. -/
theorem unknown_model_eigenstrapping (P : Measure Ω) (Y : Ω → X) (z : Ω → Z) {M M' : ℕ}
    (c : ∀ θ, X ≃ᵐ Vec (n θ)) (r : ∀ θ, Ω → Fin M → Rotations (n θ))
    (r' : ∀ θ, Ω → Fin M' → Rotations (n θ)) (θ₀ : Θ) (ν : Measure X) [IsProbabilityMeasure ν]
    (ζ : Measure Z) [IsProbabilityMeasure ζ]
    (hν : ∀ R : Rotations (n θ₀), ν.map (surrogateIn (c θ₀) R) = ν)
    (hP : MeasurePreserving (fun ω => ((Y ω, r θ₀ ω), z ω)) P
      ((ν.prod (Measure.pi fun _ : Fin M => rotLaw (n θ₀))).prod ζ))
    (hP' : MeasurePreserving (fun ω => (Y ω, r' θ₀ ω)) P
      (ν.prod (Measure.pi fun _ : Fin M' => rotLaw (n θ₀))))
    {S : ∀ _ : Θ, (Fin (M' + 1) → X) → Fin (M' + 1) → ℝ}
    (hS : ∀ i, Measurable fun s => S θ₀ s i) (hS' : Equivariant (S θ₀))
    {T : Θ → X → Z → ℝ} (hT : Measurable (Function.uncurry (T θ₀)))
    {γ α : ℝ} (hγ : 0 ≤ γ) (hα : γ ≤ α) :
    P {ω | pStar γ (fun θ => pval (S θ (collectIn (c θ) (Y ω) (r' θ ω))) 0)
        (fun θ => pval (fun i => T θ (collectIn (c θ) (Y ω) (r θ ω) i) (z ω)) 0) ≤ α}
      ≤ ENNReal.ofReal α := by
  let a : ∀ θ, MulAction (Rotations (n θ)) X := fun θ =>
    { smul := fun R y => surrogateIn (c θ) R y
      one_smul := fun y => by
        change (c θ).symm (rot 1 (c θ y)) = y
        rw [rot_one, MeasurableEquiv.symm_apply_apply]
      mul_smul := fun R Q y => by
        change (c θ).symm (rot (R * Q) (c θ y))
          = (c θ).symm (rot R (c θ ((c θ).symm (rot Q (c θ y)))))
        rw [MeasurableEquiv.apply_symm_apply, rot_mul] }
  have hm : ∀ θ, MeasurableSMul₂ (Rotations (n θ)) X := fun θ =>
    ⟨(c θ).symm.measurable.comp (measurable_rot_pair.comp
      (measurable_fst.prodMk ((c θ).measurable.comp measurable_snd)))⟩
  exact unknown_model_valid (G := fun θ => Rotations (n θ)) P Y z r r' θ₀ (rotLaw (n θ₀)) ν ζ hν
    hP hP' hS hS' hT hγ hα

end Eigen

end Eigenstrapping
