module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Packing.Hierarchy

/-! Control the norm of each inserted derivative by the next
order bound, using only the current configuration and its admissible
successors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Packing

open MeasureTheory Module
open scoped Classical ENNReal

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] {ν : Measure E}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ι : Type*} [Fintype ι] {s : List (E × ι)} {c B A δ a b t : ℝ} {M : ℕ}
    {G : List (E × ι) → ℝ → F}

/-- The geometric constants are fixed independently of any fields,
polarization labels, times or point costs. -/
structure Geometry (ν : Measure E) (c B : ℝ) (M : ℕ) : Prop where
  positive : 0 < c
  unit : c ≤ 1
  bound : 0 < B
  empty : Budget ν ∅ B
  grow : ∀ {S : Finset E} {y : E}, Budget ν S B → Admits c S y → Budget ν (insert y S) B
  overlap : ∀ S : Finset E, ∀ y ∉ S, (shrinking S y).card ≤ M

theorem geometry [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] [IsFiniteMeasure ν] (hd : finrank ℝ E = 3)
    (hm : ν ≤ μ) (hc : 0 < c) (hu : c ≤ 1) : ∃ B M, Geometry ν c B M := by
  obtain ⟨M,hM⟩ := finite_overlap E
  let B := max 1 (max (ν.real Set.univ) (cost μ c))
  have hb : 0 < B := zero_lt_one.trans_le (le_max_left ..)
  have h₀ : ν.real Set.univ ≤ B := (le_max_left _ _).trans (le_max_right ..)
  have h₁ : cost μ c ≤ B := (le_max_right _ _).trans (le_max_right ..)
  exact ⟨B,M,hc,hu,hb,Budget.empty h₀,fun h hy => h.insert hd hm hc hu h₁ hy,hM⟩

omit [Fintype ι] in
theorem Geometry.budget (h : Geometry ν c B M) (hs : History c s) : Budget ν (sites s) B := by
  induction s with
  | nil => simpa [sites] using h.empty
  | cons v s ih =>
    obtain ⟨y,j⟩ := v
    rw [History] at hs
    rw [sites_cons]
    exact h.grow (ih hs.1) hs.2

theorem Hierarchy.differentiable (h : Hierarchy ν c A δ a b G)
    (hs : History c s) (ht : t ∈ Set.Icc (0:ℝ) 1) : DifferentiableAt ℝ (G s) t := by
  obtain ⟨_,_,_,hd⟩ := h.step s hs t ht
  exact hd.differentiableAt

theorem Hierarchy.derivative {R : ℝ} (h : Hierarchy ν c A δ a b G)
    (hc : Geometry ν c B M) (hs : History c s) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hA : 0 ≤ A) (hδ : 0 ≤ δ) (hR : 0 ≤ R)
    (g : ∀ y, Admits c (sites s) y → ∀ j, ‖G ((y,j)::s) t‖ ≤ density A ((y,j)::s) * R) :
    ‖deriv (G s) t‖ ≤ density A s * (((sites s).card+1) * (δ*A*rate c B M) * R) := by
  obtain ⟨K,ha,hk,hd⟩ := h.step s hs t ht
  have hi := (hc.budget hs).integral hc.positive hc.unit hc.bound
    (show 0 ≤ δ * A^((sites s).card+1) * R by positivity)
    (hc.overlap _) hk (ha.dominated hc.positive hA hR g)
  rw [hd.deriv]
  exact hi.2.trans_eq (by unfold density; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Packing
