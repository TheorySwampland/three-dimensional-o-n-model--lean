module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Definition

/-!
# Uniform control of lattice differences on a compact configuration set

The filter pairs a mesh index with all lattice centers which land in the compact
set. This keeps the uniform quantifier when multiplying differences by
mesh-dependent scalar factors.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Critical.Interaction NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open scoped Topology ContDiff

/-- The distinct configurations form an open set, including the empty word. -/
theorem isOpen_injective_config (n : ℕ) :
    IsOpen {x : Config 2 n | Function.Injective x} := by
  refine isOpen_iff_mem_nhds.mpr ?_
  intro x hx
  change Function.Injective x at hx
  change ∀ᶠ y in 𝓝 x, ∀ ⦃i j⦄, y i = y j → i = j
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases h : i = j
  · exact Eventually.of_forall fun _ _ => h
  have hn : ∀ᶠ y in 𝓝 x, y i ≠ y j :=
    (isOpen_ne_fun (continuous_apply i) (continuous_apply j)).mem_nhds (hx.ne h)
  exact hn.mono fun _ hne he => (hne he).elim

/-- Smoothness persists along the whole list of physical derivatives. -/
theorem contDiffOn_derivatives {n : ℕ} {F : Config 2 n → ℝ}
    (h : ContDiffOn ℝ ∞ F {x | Function.Injective x}) (I : List (Fin n × Fin 3)) :
    ContDiffOn ℝ ∞ (derivatives I F) {x | Function.Injective x} := by
  induction I with
  | nil => exact h
  | cons p I ih =>
    change ContDiffOn ℝ ∞
      (fun x => fderiv ℝ (derivatives I F) x (Pi.single p.1 (Pi.single p.2 1))) _
    exact (ih.fderiv_of_isOpen (isOpen_injective_config n) (by simp)).clm_apply
      contDiffOn_const

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Δ B : ℝ} {z : Spacing → Spacing}
    {D : Calibration} {K : Correlations} {a : ℕ → Spacing} {n : ℕ} {s : Fin n → Slot}
    {L : Set (Config 2 n)}

/-- Allow every lattice configuration whose physical positions belong to `L`. -/
def meshFilter (a : ℕ → Spacing) (L : Set (Config 2 n)) : Filter (ℕ × (Fin n → Site)) :=
  comap Prod.fst atTop ⊓ principal {p | position (a p.1) ∘ p.2 ∈ L}

/-- Eventual bounds in this filter are precisely uniform lattice bounds. -/
theorem eventually_meshFilter {P : ℕ × (Fin n → Site) → Prop} :
    (∀ᶠ p in meshFilter a L, P p) ↔
      ∀ᶠ k in atTop, ∀ x, position (a k) ∘ x ∈ L → P (k, x) := by
  rw [meshFilter, eventually_inf_principal, eventually_comap]
  constructor
  · exact fun h => h.mono fun k hk x hx => hk (k, x) rfl hx
  · intro h
    filter_upwards [h] with k hk
    rintro ⟨j, x⟩ rfl
    exact hk x

theorem tendsto_meshIndex (a : ℕ → Spacing) (L : Set (Config 2 n)) :
    Tendsto Prod.fst (meshFilter a L) atTop :=
  tendsto_comap.mono_left inf_le_left

/-- Rephrase the separated difference estimate as a vanishing uniform error. -/
theorem tendsto_meshError (h : Separated ν Δ B z D K a) (hs : ∀ i, Allowed D a (s i))
    (I : List (Fin n × Fin 3)) (hL : IsCompact L) (hi : ∀ y ∈ L, Function.Injective y) :
    Tendsto (fun p : ℕ × (Fin n → Site) =>
      differences (a p.1) I (word ν Δ B z D (a p.1) p.1 s) p.2 -
        (∏ i, coefficient D (s i)) * derivatives I (K n (label ∘ s)) (position (a p.1) ∘ p.2))
      (meshFilter a L) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => eventually_meshFilter.mpr ?_
  simpa only [Real.dist_eq, sub_zero] using h n s hs I L hL hi ε hε

/-- The finite differences of a separated word are eventually bounded on the
same compact set, with no restriction on the length of the difference list. -/
theorem bounded_meshDifferences
    (hK : ∀ n u, ContDiffOn ℝ ∞ (K n u) {x | Function.Injective x})
    (h : Separated ν Δ B z D K a) (hs : ∀ i, Allowed D a (s i))
    (I : List (Fin n × Fin 3)) (hL : IsCompact L) (hi : ∀ y ∈ L, Function.Injective y) :
    IsBoundedUnder (· ≤ ·) (meshFilter a L) (norm ∘ fun p : ℕ × (Fin n → Site) =>
      differences (a p.1) I (word ν Δ B z D (a p.1) p.1 s) p.2) := by
  have hder := (contDiffOn_derivatives (hK n (label ∘ s)) I).continuousOn.mono
    (show L ⊆ {y | Function.Injective y} from fun y hy => hi y hy)
  obtain ⟨C, hC⟩ := hL.exists_bound_of_continuousOn
    (hder.const_mul (∏ i, coefficient D (s i)))
  apply isBoundedUnder_of_eventually_le (a := 1 + C)
  refine eventually_meshFilter.mpr ?_
  filter_upwards [h n s hs I L hL hi 1 one_pos] with k hk
  intro x hx
  exact (norm_le_norm_sub_add _ _).trans
    (add_le_add (by rw [Real.norm_eq_abs]; exact (hk x hx).le) (hC _ hx))

/-- A finite family of old words is stable under vanishing scalar perturbations.
The scalar error can depend on the word and the mesh, but is independent of
the lattice centers. -/
theorem tendsto_meshCombination {ι : Type} [Fintype ι]
    (hK : ∀ n u, ContDiffOn ℝ ∞ (K n u) {x | Function.Injective x})
    (h : Separated ν Δ B z D K a) (t : ι → Fin n → Slot)
    (ht : ∀ b i, Allowed D a (t b i)) (r : ι → ℕ → ℝ) (hr : ∀ b, Tendsto (r b) atTop (𝓝 0))
    (I : List (Fin n × Fin 3)) (hL : IsCompact L) (hi : ∀ y ∈ L, Function.Injective y) :
    Tendsto (fun p : ℕ × (Fin n → Site) =>
      ∑ b, r b p.1 * differences (a p.1) I (word ν Δ B z D (a p.1) p.1 (t b)) p.2)
      (meshFilter a L) (𝓝 0) := by
  have hb := fun b => (hr b).comp (tendsto_meshIndex a L) |>.zero_mul_isBoundedUnder_le
    (bounded_meshDifferences hK h (ht b) I hL hi)
  simpa only [Finset.sum_const_zero, Function.comp_apply] using
    tendsto_finsetSum Finset.univ (fun b _ => hb b)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
