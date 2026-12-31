module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Interpret.Tested
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Interpret.Gram

/-! The finite high lift and literal geometric shrinking give the same
answer in every remote socket on the arc. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Supply

open Critical Network Network.Flow Network.Flow.Slot Filter
open Network.Eliminate (low)
open Interpret (Stamp Realizes Match tested_raw)
open Letter.Period.Magnetic Letter.Period.Magnetic.Initial
open Initial.Window (shrink shrink_point shrink_tested reduced)
open Mark (Book)
open scoped Topology Ring

variable {Q : FieldLaw 2} {Δ p d u : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {η : Wide} (X : Supply κ Q Δ p d u η)
local notation "W" => Table.Map X.F.Tone
local notation "E" => Mass X.F u

theorem socket :
    ∀ᶠ v in 𝓝 X.base, ∀ _ : Stamp X.h X.m.a X.o v, ∀ O : Family,
      Book.Remote X.F O → ∀ (n : ℕ) (z : E),
      pairing X.h.fit.one X.h.upper η O X.o v (shrink X.h n z) =
      pairing X.h.fit.one X.h.upper η O X.o v (X.arc n v z) := by
  filter_upwards [X.realizes] with v hv t O hO n z
  let P := pairing X.h.fit.one X.h.upper η O X.o v
  have hp : Tested P := ⟨_,fun _ => rfl⟩
  have hs : Tested (fun M => P (shrink X.h n M)) :=
    shrink_tested X.h n (readAt X.h.fit.one X.h.upper η O X.o v)
  have hr : Tested (fun M => P (X.arc n v M)) :=
    tested_raw X.h X.o v X.c (X.gram v)⁻¹ʳ n P hp
  refine congrFun (hs.ext_point η hr fun w => ?_) z
  obtain ⟨U,_,hu⟩ := t.b.socket t.L t.D X.h X.c hO
  let V := X.m.a^count O.2 • U
  have he (w : Local X.F u) : P (High.atom X.m.a η w) = V (t.state w) :=
    t.socket hO hu w
  have h₁ : Match X.m.a η t.state (shrink X.h n (High.atom X.m.a η w))
      ((t.chain.T^n) (t.state w)) := by
    have hc : count (reduced X.h n w).val.2 = count w.val.2 := count_scale _ _
    rw [← t.smaller,High.atom,map_smul,shrink_point,← hc]
    exact .atom _
  have h₂ := (hv t).lift (Match.atom w) n
  have hh := (h₁.read P V he).trans (h₂.read P V he).symm
  change P (shrink X.h n (High.atom X.m.a η w)) = P (X.arc n v (High.atom X.m.a η w)) at hh
  rw [High.atom,map_smul,map_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at hh
  exact mul_left_cancel₀ (pow_ne_zero _ (inv_ne_zero t.positive.ne')) hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Supply
end
