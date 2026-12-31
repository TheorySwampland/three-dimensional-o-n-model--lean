module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Arm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Denominator

/-! In the compensated variables the Laurent operator still acts on
bounded bilateral sequences. The coefficient at degree n must now
be divided by the full radius to power n. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High

open Network.Flow Network.Flow.Slot
open Filter
open scoped Topology Ring

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {F : Frame κ} {u γ a : ℝ} {η : Wide} (h : Room F u η γ) (p : Placement F u)

local notation "E" => Mass F u
local notation "V" => (κ → ℝ)

/-- Outer readings and ladders are supplied in the new weight. -/
def relay (a : ℝ) (v : ListTable κ) (g : E →L[ℝ] V) : E →L[ℝ] Line V :=
  ((denominator F γ v)⁻¹ʳ).comp ((Line.move 0 g).comp ((a • h.positive).comp Line.atom))

def kernel (a : ℝ) (v : ListTable κ) (g : E →L[ℝ] V) : Line E →L[ℝ] Line E :=
  1 + a • h.positive + (a • h.positive).comp ((Line.move 0 (p.column η)).comp
    (((denominator F γ v)⁻¹ʳ).comp ((Line.move 0 g).comp (a • h.positive))))

def residual (a : ℝ) (v : ListTable κ) (g : E →L[ℝ] V) (n : ℕ) : E →L[ℝ] E :=
  extract (a*γ) n (kernel h p a v g)

variable (v : ListTable κ) (g : Mass F u →L[ℝ] κ → ℝ)

theorem residual_le (ha : 0 < a) (n : ℕ) :
    ‖residual h p a v g n‖ ≤ ‖kernel h p a v g‖ * ((a*γ)⁻¹)^n :=
  extract_le (mul_pos ha h.radius) _ _

theorem relay_equation (a : ℝ) (hu : IsUnit (denominator F γ v)) (x : E) :
    denominator F γ v (relay h a v g x) = Line.move 0 g ((a • h.positive) (Line.atom x)) :=
  congrArg (fun t : Transfer κ => t (Line.move 0 g ((a • h.positive) (Line.atom x))))
    (Ring.mul_inverse_cancel _ hu)

theorem relay_past (a : ℝ) (hu : IsUnit (denominator F γ v)) (x : E) (j : ℤ) (hj : j ≤ 0) :
    denominator F γ v (relay h a v g x) j = 0 := by
  rw [relay_equation h v g a hu,Line.move_apply,sub_zero,(positive_causal h a).before x hj,map_zero]

theorem apply_kernel (a : ℝ) (x : E) :
    kernel h p a v g (Line.atom x) = (1 + a • h.positive) (Line.atom x) +
      (a • h.positive) (Line.move 0 (p.column η) (relay h a v g x)) := rfl

theorem coefficient (a : ℝ) (n : ℕ) (x : E) :
    residual h p a v g n x = ((a*γ)⁻¹)^n • kernel h p a v g (Line.atom x) n := rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High
end
