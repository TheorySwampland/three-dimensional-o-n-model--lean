module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Matching
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Response

/-! The finite lift is defined independently of any spectral splitting.
When the two responses agree on the past, its correction is an exact
difference at index zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High

open Network.Flow Network.Flow.Slot

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {F : Frame κ} {u γ a : ℝ} {η : Wide} (h : Room F u η γ) (p : Placement F u)

local notation "E" => Mass F u
local notation "V" => (κ → ℝ)

def raw (a : ℝ) (D : Block κ) (r : E →L[ℝ] V) (n : ℕ) : E →L[ℝ] E :=
  ((a*γ)⁻¹)^n • renewal (fun j => a • h.advance j) (p.column η) D r n

variable {v : ListTable κ} {r : Mass F u →L[ℝ] κ → ℝ} {D C : Block κ}

theorem raw_eq (ha : 0 < a) (hu : IsUnit (denominator F γ v)) (hD : ∀ b, D (C b) = b)
    (hZ : denominator F γ v = Line.move 0 C - (Line.move 0 r).comp
      ((a • h.positive).comp (Line.move 0 (p.column η))))
    (x y : E) (n : ℕ)
    (hz : ∀ j ≤ (0:ℤ), (relay h a v r x - delay n (relay h a v r ((a*γ)^n • y))) j = 0) :
    raw h p a D r n x = residual h p a v r n x + (y - residual h p a v r 0 y) := by
  let z := (a*γ)^n • y
  have hm := matching (positive_sum h a) hD hZ x z _ _ n
    (relay_equation h v r a hu x) (relay_equation h v r a hu z) hz
  have he (b : E) : whole (a • h.positive) (p.column η) b (relay h a v r b) =
      kernel h p a v r (Line.atom b) := rfl
  rw [he,he] at hm
  have h₀ : residual h p a v r 0 z = kernel h p a v r (Line.atom z) 0 := by
    rw [coefficient,pow_zero,one_smul,Nat.cast_zero]
  rw [← h₀] at hm
  rw [raw,_root_.smul_apply,hm,smul_add,coefficient h p v r a n]
  unfold z
  rw [map_smul,← smul_sub,smul_smul,← mul_pow,inv_mul_cancel₀ (mul_pos ha h.radius).ne',
    one_pow,one_smul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High
end
