module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Motion.Rescale

/-! Similarities of a law acting on its plane. They act by substitution
also on the bounded real multipliers of the shared record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Critical Critical.Interaction Filter MeasureTheory Set QFTInfra.Foundation
open Planar.Recovery.Plane (space)
open Planar.Recovery.Plane.Sheet (multiplier multiplier_apply mul_ae)
open Selection.Letter.Packet.Field.Plane (zeroRecord zeroRecord_le move_record)
open Selection.Letter.Packet.Field.Annulus (move moveEquiv move_preserving)
open UniqueCFT.Geometry.Wedge (Motion)
open Thermal.Dose.Transport.Physical (Composes)

variable {Q : FieldLaw 2} {g : Field 2 ≃ᵐ Field 2}

namespace Keeps

variable (h : Keeps Q g)

/-- The reversible action on the plane. -/
def motion : Motion (space Q) :=
  LinearIsometryEquiv.ofSurjective h.act fun x => ⟨_,h.act_symm x⟩

theorem motion_apply (x : space Q) : h.motion x = h.act x := rfl

theorem multiplier_action (F : Field 2 → ℝ) (hF : Measurable[zeroRecord] F)
    (hb : ∀ ω, |F ω| ≤ 1) (x : space Q) :
    h.act (multiplier Q F hF hb x) =
      multiplier Q (F ∘ g) (hF.comp h.forward) (fun ω => hb (g ω)) (h.act x) := by
  apply Subtype.ext
  apply Lp.ext
  rw [h.act_val,multiplier_apply,multiplier_apply,h.act_val]
  refine (h.lift_ae _).trans
    ((h.preserving.quasiMeasurePreserving.ae_eq_comp (mul_ae _ _ _ _ _)).trans ?_)
  refine EventuallyEq.trans ?_ (mul_ae _ _ _ _ _).symm
  filter_upwards [h.lift_ae x.val] with ω he
  change (F (g ω) : ℂ) * x.val (g ω) = (F (g ω) : ℂ) * h.lift x.val ω
  rw [he]
  rfl

theorem composes {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {j : space Q →ₗᵢ[ℂ] H} {w : Motion H} (hw : ∀ x, w (j x) = j (h.act x)) :
    Composes j w := by
  refine ⟨h.motion,hw,fun F hF hb =>
    ⟨F ∘ g.symm,hF.comp h.back,fun ω => hb (g.symm ω),fun x => ?_⟩⟩
  change multiplier Q F hF hb (h.act x) = h.act (multiplier Q _ _ _ x)
  apply h.symm.act.injective
  have hf (x : space Q) : h.symm.act (h.act x) = x := h.symm.act_symm x
  rw [h.symm.multiplier_action,hf,hf]

end Keeps

namespace Disk

variable {Δ : ℝ} {u : Point 2} {s : ℝ}

theorem move_keeps (h : Stress.ConformalLaw Q Δ) (hu : u 0 = 0) : Keeps Q (moveEquiv u) := by
  refine ⟨move_preserving h u,move_record (a := 0) (b := 0) ?_,
    move_record (a := 0) (b := 0) (u := -u) ?_⟩
  · rwa [sub_zero]
  · rw [Pi.neg_apply,hu,neg_zero,sub_zero]

theorem scale_component (Δ : ℝ) (hs : 0 < s) (i : Fin (2 : ℕ+)) (f : RealTest) :
    scaleTest Δ hs (componentTest (N := 2) i f) = componentTest (N := 2) i (stretch Δ (inv_pos.mpr hs) f) := by
  refine SchwartzMap.ext fun x => ?_
  rw [scaleTest_apply,componentTest_apply,componentTest_apply,stretch_apply,Real.inv_rpow hs.le,
    inv_inv,mul_smul]

theorem move_component (u : Point 2) (i : Fin (2 : ℕ+)) (f : RealTest) :
    SchwartzMap.compSubConstCLM ℝ u (componentTest (N := 2) i f) =
      componentTest (N := 2) i (SchwartzMap.compSubConstCLM ℝ u f) := by
  refine SchwartzMap.ext fun x => ?_
  rw [SchwartzMap.compSubConstCLM_apply,componentTest_apply,componentTest_apply,
    SchwartzMap.compSubConstCLM_apply]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Disk
