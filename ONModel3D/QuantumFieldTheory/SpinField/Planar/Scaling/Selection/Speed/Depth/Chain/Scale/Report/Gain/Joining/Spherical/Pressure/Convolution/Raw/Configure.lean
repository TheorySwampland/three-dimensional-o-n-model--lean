module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution.Raw.Clip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Patch.Raw.Configured
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Guard
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Choose one model for the weak kernel, arm stations and global readings
before constructing the physical measure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution.Raw

open Finset Network Network.Flow
open Mixed (Graph)
open Spherical.Projection.Registration
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open scoped Classical

variable {κ : Type} {F : Frame κ} {M : Model F} {s : ℝ}

open Mixed.Magnetic.Raw (globalAt)
variable [Fintype κ] {o : F.Tables} {l : Grade.Gain F o} {book : Mark.Book κ}
    {η : Wide} {C A Δ : ℝ} (p : Grade.Raw l book η C A Δ)
    {I : Type} {u : I → Atlas.Space} {t : Finset I} {B : ℝ}

open Critical (Spacing)
open Mixed.Magnetic (mark mark_pos width height slope)
open Real (exp_le_exp)

set_option maxHeartbeats 880000 in
theorem joint_configure {K A₁ : ℝ} (l : Grade.Gain F o) (book : Mark.Book κ)
    (η : Wide) (C A Δ C₀ : ℝ) (hf : Fit F) (hA : F.protect ≤ A₁)
    (hF : Fit {F with protect := A₁}) (he : F.ends = book.ends) (hb : book.hi ≤ 1/12)
    (hl : 6 ≤ F.long) (hk : 16 ≤ K) {ε : ℝ} (hε : 0 < ε)
    (hs : ε*Arm.width F (K/4) ≤ 1) (hη : η.val ≤ 1)
    (hw : η.val*Mixed.Pocket.surface (width F book) ≤ ε) :
    ∃ (M : Model F) (t : Spacing), M.loss = ε ∧ M.guard = 16*(A₁*F.period) ∧
      M.mark = mark l η ∧ C₀ ≤ M.cost ∧
      Patch.Raw.Configured M K t l book η C A Δ ∧
      ∀ s : ℝ, 0 < s → s ≤ 1 → M.radius*s ≤ 1 → ∃ B : ℝ,
        ∀ (p : Grade.Raw l book η C A Δ) {I : Type} (u : I → Atlas.Space) (v : Finset I),
          Priced p M u s v B := by
  obtain ⟨D,_,hD⟩ := Patch.Raw.measured l book η C A Δ hf he
  obtain ⟨E,_,hE⟩ := Mixed.Magnetic.Raw.registration l book η C A Δ hf he
  have ha := zero_lt_one.trans_le l.one
  let M₀ := Arm.strong hf hA hF hk (le_refl (1:ℝ)) hε ha
  let price := fun d => Patch.scalarFee l book η C Δ d M₀
  let L := max (max 1 C₀) (max (price D) (price E))
  have hL : 1 ≤ L := (le_max_left ..).trans (le_max_left ..)
  let M₁ := Arm.strong hf hA hF hk hL hε ha
  let M : Model F := {M₁ with mark := mark l η, mark_pos := mark_pos l η}
  obtain ⟨t,ht⟩ := Patch.tiny M hf
  have h := Arm.strong_geometry hf hA hF hk hL hε ha hl
  have hg : Arm.Geometry M K := ⟨h.large,h.long,h.pos,h.surround,h.fit⟩
  have hr : K = 4*M.radius := by change K = 4*(K/4); ring
  have hm : mark l η ≤ M₁.mark := mul_le_mul_of_nonneg_left (exp_le_exp.mpr hη)
    (div_pos (markPrice_pos F.ratio.property) ha).le
  have hc := Arm.strong_conditions hf hA hF hk hL hε ha hs
  have hp₀ : Arm.Conditions M (l.a*F.ratio.val^3) :=
    ⟨hc.pos,(mul_le_mul_of_nonneg_left hm hc.pos.le).trans hc.price,hc.cost,hc.small⟩
  have hd : price D ≤ L := (le_max_left _ _).trans (le_max_right ..)
  have hu : price E ≤ L := (le_max_right _ _).trans (le_max_right ..)
  have h₀ : C₀ ≤ L := (le_max_right ..).trans (le_max_left ..)
  refine ⟨M,t,rfl,rfl,rfl,h₀,⟨⟨hf,Patch.small he hb,ht,hg.pos,hr.le⟩,hr,hg,
    hp₀,?_⟩,?_⟩
  · exact hD M (by linarith only [hg.large]) hd le_rfl hw
  intro s hp hq hR
  let c := Mixed.Pocket.farCost (width F book) (height C η) (slope F η)
    (Atlas.Gap.allowance*(s^3)⁻¹)
  refine ⟨|c|,fun p _ _ _ => ⟨abs_nonneg _,fun g hg => ?_⟩⟩
  exact ((hE M hu le_rfl hw p hg hp hR).1 hq).trans
    (mul_le_mul_of_nonneg_right (le_abs_self c) (M.price_pos s g).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution.Raw
end
