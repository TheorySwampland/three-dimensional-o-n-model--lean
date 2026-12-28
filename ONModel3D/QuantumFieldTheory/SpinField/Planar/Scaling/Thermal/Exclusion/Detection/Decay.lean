module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Gaps

/-! Choice of all four geometric parameters on the original
physical sources, before replacing their prediction walls. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Delete.Bond (Sample labels edge label_eq connected_mono signed record)
open Colour (Leg)
open Wall (Geometry active scale)
open XY.Current (internalBonds mem_internal)
open NonGaussian.Charge.Tail (radius)
open NonGaussian.NearLeg (cast_radius)

open Mixing (Between)
open Critical.Cut (box_subset)
open scoped Topology

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {P : ι → Wall.Pair}
  {A C d α : ℝ} {B K R G S T : ℕ}

/-- Increase the aspect ratio to any prescribed lower bound, leaving the
two sources and the refining filter unchanged. -/
theorem Decay.mixing (h : Decay l N P α d C)
    (ht : Current.BoundedTwist) (hα : 0 ≤ α) (hd : d < α)
    (ha : SourceBounds l N P d A) (hn : Tendsto N l atTop)
    (hm : Tendsto (fun i => ∫ σ, (P i).source σ ∂Wall.vacuum) l (𝓝 1)) :
    ∀ R₀ : ℕ, ∃ R G B K : ℕ, R₀ ≤ R ∧ 1 ≤ G ∧ 8 < B ∧ 256 ≤ K ∧
      4 * width R G 24 ≤ B ∧ ∀ e, ∀ᶠ i in l, Mixed (P i) B K (N i) R G e := by
  obtain ⟨G,hG,hgap⟩ := gaps ht hα hd A C
  intro R₀
  let R := max R₀ 4
  let B := max 9 (4 * width R G 24)
  have hB : 8 < B := lt_of_lt_of_le (by decide : 8 < 9) (le_max_left ..)
  refine ⟨R,G,B,256,le_max_left ..,by omega,hB,le_rfl,le_max_right ..,?_⟩
  exact hgap (le_max_right ..) hB le_rfl ha hn hm h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection
end
