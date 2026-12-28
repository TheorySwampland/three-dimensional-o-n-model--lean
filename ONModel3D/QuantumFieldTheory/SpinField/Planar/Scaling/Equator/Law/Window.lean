module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Window.Probe

/-! Uniform zero density of windows missing all fixed-field
neighborhoods, in continuous time and at any positive sampling step.
The radius is fixed before the averaging length tends to infinity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Window

open Critical Critical.Interaction MeasureTheory NonGaussian Orbit Filter Set
open Selection.Speed (spacing)
open scoped Topology

private theorem sup_zero {α : Type*} {l : Filter α} {t₀ : ℝ} {g : α → ℝ → ℝ}
    (hn : ∀ᶠ i in l, ∀ t ≥ t₀, 0 ≤ g i t)
    (hu : ∀ ε > (0 : ℝ), ∀ᶠ i in l, ∀ t ≥ t₀, g i t < ε) :
    Tendsto (fun i => ⨆ t : Ici t₀, g i t) l (𝓝 0) := by
  let t : Ici t₀ := ⟨t₀, le_rfl⟩
  have : Nonempty (Ici t₀) := ⟨t⟩
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [hn, hu _ (half_pos he)] with i h₀ h₁
  have hb : BddAbove (range (fun x : Ici t₀ => g i x)) :=
    ⟨ε / 2, forall_mem_range.mpr fun x => (h₁ _ x.property).le⟩
  have hp := (h₀ _ t.property).trans (le_ciSup hb t)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hp]
  exact (ciSup_le fun x : Ici t₀ => (h₁ _ x.property).le).trans_lt (half_lt_self he)

def outside (Y : ℝ → FieldLaw 2) (F : Set (FieldLaw 2))
    (U : FieldLaw 2 → Set (FieldLaw 2)) (L : ℝ) : Set ℝ :=
  {t | ∀ μ ∈ F, ∃ u : ℝ, |u| ≤ L ∧ Y (t + u) ∉ U μ}

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {m δ D : FieldLaw 2 → ℝ} {r : ℝ} {U : FieldLaw 2 → Set (FieldLaw 2)}

/-- The supremum is over all moving starts, with no restriction
between the starting time and the averaging length. -/
theorem density_zero (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hi : Increment (clusterLaws ν S p) (timeAct p) m δ)
    (hu : UpperSemicontinuousOn m (clusterLaws ν S p))
    (a : Axis (clusterLaws ν S p) (timeAct p) δ D r)
    (hU : ∀ μ ∈ fixed (clusterLaws ν S p) (timeAct p), U μ ∈ 𝓝 μ) (L t₀ : ℝ) :
    let Y := law ν S (probeUnit ν S p) ∘ spacing
    let A := outside Y (fixed (clusterLaws ν S p) (timeAct p)) U L
    Tendsto (fun T : ℝ => ⨆ t : Ici t₀, volume.real (Icc t.val (t.val + T) ∩ A) / T)
      atTop (𝓝 0) ∧
    ∀ s : ℝ, 0 < s →
      Tendsto (fun n : ℕ => ⨆ t : Ici t₀, count A s t n / n) atTop (𝓝 0) := by
  intro Y A
  let V (μ : FieldLaw 2) := law ν S (probeUnit ν S p) ⁻¹' U μ
  have hV : ∀ μ ∈ fixed (clusterLaws ν S p) (timeAct p),
      V μ ∈ atBot ⊓ comap (law ν S (probeUnit ν S p)) (𝓝 μ) :=
    fun μ hμ => mem_inf_of_right (preimage_mem_comap (hU μ hμ))
  constructor
  · refine sup_zero (g := fun T t => length A t T / T) ?_
      (fun _ he => probe_length hν hS hp hi hu a hV L t₀ he)
    filter_upwards [eventually_ge_atTop 0] with T hT
    exact fun _ _ => div_nonneg measureReal_nonneg hT
  · intro s hs
    refine sup_zero (g := fun n t => count A s t n / n) ?_
      (fun _ he => probe_count hν hS hp hi hu a hV L t₀ hs he)
    refine .of_forall fun n t _ => ?_
    rw [count_card]
    positivity

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Window
end
