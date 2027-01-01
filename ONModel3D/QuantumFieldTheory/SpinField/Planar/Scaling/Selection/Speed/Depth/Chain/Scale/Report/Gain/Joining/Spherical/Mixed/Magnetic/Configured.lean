module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Connected
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Patch.Configured
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Fix a single model for local arm readings and connected
global readings. Only the price per item is increased. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic

open Finset Filter Network Network.Flow Network.Flow.Mark
open Projection.Registration
open Pressure.Geometry (contact)
open Critical (Spacing)
open Atlas (Cell)
open Real (exp exp_le_exp)
open scoped Classical Topology

variable {κ : Type} [Fintype κ] {F : Frame κ} {o : F.Tables} {K : ℝ}

set_option maxHeartbeats 1000000 in
theorem configure (l : Grade.Gain F o) (book : Book κ) (η : Wide)
    (C A Δ : ℝ) (hf : Fit F) (he : F.ends = book.ends) (hb : book.hi ≤ 1/12)
    (hl : 6 ≤ F.long) (hk : 16 ≤ K) {ε : ℝ} (hε : 0 < ε)
    (hs : ε*Arm.width F (K/4) ≤ 1) (hη : η.val ≤ 1)
    (hw : η.val*Pocket.surface (width F book) ≤ ε) :
    ∃ (M : Model F) (t : Spacing), M.loss = ε ∧ M.guard = 16*(F.protect*F.period) ∧
      Patch.Configured M K t l book η C A Δ ∧
      ∀ H : ℝ, ∀ hH : 0 ≤ H, ∃ J ≥ (0:ℝ), ∀ᶠ n : ℕ in atTop,
      ∀ (p : Grade.Sample l book η C A Δ) (I : Finset (Cell n)) (g : Graph),
        (contact n H hH).Connected I → M.Valid Cell.center (1/n) I g →
        |globalAt p M g| ≤ exp (J*I.card)*M.price (1/n) g := by
  obtain ⟨D,_,hD⟩ := Patch.measured l book η C A Δ hf he
  obtain ⟨E,_,hE⟩ := connected l book η C A Δ hf he
  have ha := zero_lt_one.trans_le l.one
  let M₀ := Arm.setup hf hk (le_refl (1:ℝ)) hε ha
  let price := fun d => Patch.scalarFee l book η C Δ d M₀
  let L := max 1 (max (price D) (price E))
  have hL : 1 ≤ L := le_max_left ..
  let M := Arm.setup hf hk hL hε ha
  obtain ⟨t,ht⟩ := Patch.tiny M hf
  have hg : Arm.Geometry M K := Arm.geometry hf hk hL hε ha hl
  have hr : K = 4*M.radius := by change K = 4*(K/4); ring
  have hm : mark l η ≤ M.mark := mul_le_mul_of_nonneg_left (exp_le_exp.mpr hη)
    (div_pos (markPrice_pos F.ratio.property) ha).le
  have hd : price D ≤ L := (le_max_left _ _).trans (le_max_right ..)
  have hu : price E ≤ L := (le_max_right _ _).trans (le_max_right ..)
  refine ⟨M,t,rfl,rfl,⟨⟨hf,Patch.small he hb,ht,hg.pos,hr.le⟩,hr,hg,
    Arm.conditions hf hk hL hε ha hs,?_⟩,hE M hu hm hw⟩
  exact hD M (by linarith only [hg.large]) hd hm hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic
end
