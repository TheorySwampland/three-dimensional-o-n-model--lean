module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Width.Stamp
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Leading.Observed

/-! The magnetic normalization at a moving sample uses the same scalar and the same measured stamp at both widths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Free

open Filter Finset Network Network.Flow
open Slot (Mass Room)
open Network.Eliminate (low)
open High.Interpret (Stamp)
open Symmetry.Cube (PhysicalLaw Cover probe)
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Recovery (reprice)
open Report (Step zone)
open Recovery.Letter
open Recovery.Letter.Restart.Symmetry (Group3 bits)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Terminal (rule)
open scoped Topology Classical

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u σ : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    {η θ : Wide} (X : High.Supply κ Q Δ p d u η) (hw : η.val ≤ θ.val)
    (hθ : θ.val ≤ 1/10) {k : ℕ}

local notation "V" => X.atWidth θ hθ
local notation "w" => X.F.widen η.val θ.val
local notation "R" => reprice (F := X.F) (le_refl u) hw

set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 180000

include hw in
theorem widened_factor :
    ∀ᶠ x in 𝓝 X.base, Slot.factor (V).o θ (w x) = Slot.factor X.o η x := by
  have ht : Tendsto w (𝓝 X.base) (𝓝 (V).base) := by
    rw [← show w X.base = (V).base from X.F.slice_widen X.stable η θ hw]
    exact (w).continuous.tendsto _
  filter_upwards [Slot.factor_formula X.o η X.valid.paid,
    ht.eventually (Slot.factor_formula (V).o θ (V).valid.paid)] with x hx hy
  rw [hx,hy]
  change Flow.value X.F.cost _ (X.F.put X.o θ.width (w x)) _ _ /
    Flow.value X.F.cost _ (X.F.put X.o θ.width (w x)) _ _ = _
  rw [← X.F.value_put X.stable η θ hw]
  rfl

theorem magnetic :
    ∀ᶠ x in 𝓝 X.base, ∀ T : Stamp X.h X.m.a X.o x, X.Magnetic σ k x T →
      (V).Magnetic σ k (w x) (Seed.Width.widened X hw hθ T) := by
  filter_upwards [widened_factor X hw hθ] with x hs T hT
  refine ⟨hT.similar,hT.invariant,hT.keeps,hT.balanced,?_,hT.positive,?_,?_⟩
  · rw [hs]
    exact hT.leading
  · rw [hs]
    exact hT.diagonal
  have hd : Slot.dimension (V).o θ (w x) = Slot.dimension X.o η x := by
    unfold Slot.dimension
    rw [hs]
    rfl
  erw [hd]
  exact hT.center

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Free
end
