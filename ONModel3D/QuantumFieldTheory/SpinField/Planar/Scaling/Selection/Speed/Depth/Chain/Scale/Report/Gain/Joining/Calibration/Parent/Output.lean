module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Normalize
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad.Exchange.Branch

/-! The zero-sum output is rescaled only after the measured gap
identity has been used. Both radii costs are fixed before the parent
width is selected. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent

open Finset Network Network.Flow Acceleration
open Slot (Mass Room)
open Letter.Period.Magnetic
open Precision.Activity (size residue)
open UniqueCFT.Report (Law)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Gap.Broad (Buffer Solution)
open scoped Classical

variable {κ A : Type} [Fintype A] {F : Frame κ} {u r δ γ t C J : ℝ}
    {η : Wide} {m : ℕ} (l : Length F u r δ)
    {h : Room F u η γ} {o : F.Tables} {U : A → Mass F u}
    {K : Reference.Channel (width m) A} {hc : Meet.Mixing.Interior K}
    {b : Buffer F m u (Length.width F δ) t} (y : Solution b h o U hc J C)
    (p : Law A) (d : Entries A F (r*(1/2+δ)) r) (z : Site)

def narrow (h : Room F u η γ) :=
  l.down.move η h.fit.one h.upper

def response (a : A) :=
  place r z (narrow l h (y.output (Symmetry.based p (inputs l h m d z)) a))

theorem response_sum : ∑ a, response l y p d z a = 0 := by
  simp only [response,← map_sum,y.zero,map_zero]

theorem response_bound {D : Finset (Finset Site)} {q H : ℝ}
    (ho : Precision.Fast.On q D d H) (ht : 0 ≤ H)
    (hz : ∀ x, {x} ∉ D → d {x} = 0) :
    size (response l y p d z) ≤ l.down.cost η * (C * (l.up.cost η * H)) := by
  have hU := zero_le_one.trans (l.up.cost_one η)
  have hD := zero_le_one.trans (l.down.cost_one η)
  have h₀ : size (y.output (Symmetry.based p (inputs l h m d z))) ≤ C * (l.up.cost η * H) :=
    y.bound p _ _ (mul_nonneg hU ht) (input_bound l h d z ho ht hz)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₀ hD)
  unfold size
  rw [mul_sum]
  exact sum_le_sum fun a _ => (place_norm z _).trans
    ((narrow l h).le_of_opNorm_le (l.down.norm_move _ _ _) _)

def fraction (η : Wide) := (4 * (l.down.cost η * l.up.cost η))⁻¹

theorem fraction_pos (η : Wide) : 0 < fraction l η := by
  have hD := zero_lt_one.trans_le (l.down.cost_one η)
  have hU := zero_lt_one.trans_le (l.up.cost_one η)
  unfold fraction
  positivity

theorem fraction_eq (η : Wide) (R H : ℝ) :
    l.down.cost η * (fraction l η * R * (l.up.cost η * H)) = R/4*H := by
  have hD := zero_lt_one.trans_le (l.down.cost_one η)
  have hU := zero_lt_one.trans_le (l.up.cost_one η)
  rw [fraction]
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent
end
