module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane.Obligation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution.Raw.Configure
import Mathlib.Tactic.NormNum

/-! Price both the local and terminal single readings before the occurrence budget, at the exact central sample. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane

open Network Network.Flow Spherical
open Projection.Registration
open Quote (thin fineLoss)
open Mixed.Magnetic (mark height width slope)
open scoped Classical

variable {κ : Type} [Fintype κ] {F : Frame κ} {o : F.Tables}
    (l : Grade.Gain F o) (b : Mark.Book κ) (C A Δ ξ : ℝ)

def fee (C Δ D ξ : ℝ) :=
  Mixed.Pocket.itemCost F (width F b) D (Mixed.Magnetic.base l cold) (Mixed.Magnetic.bound F Δ)
    (height C cold) (mark l cold) (slope F cold) (fineLoss F ξ) (1 + (16*width F b)*(36*F.period*24))

omit [Fintype κ] in
theorem fee_eq (D : ℝ) (M : Model F) (hR : M.radius = 24) (hL : M.loss = fineLoss F ξ) :
    Patch.scalarFee l b cold C Δ D M = fee l b C Δ D ξ := by
  rw [Patch.scalarFee,Mixed.Pocket.stretchBy,hR,hL,fee]

def Funded (P : ℝ) : Prop :=
  ∀ M : Model F, M.radius = 24 → M.loss = fineLoss F ξ → mark l cold ≤ M.mark → P ≤ M.cost →
    (∀ (p : Grade.Raw l b cold C A Δ) {ι : Type} (u : ι → Atlas.Space) (x : ι)
      (h : Arm.Anchor (u x)), ∃ L : Patch.Station M u x (Patch.sizeFee F b cold C M),
        L.read = Mixed.Magnetic.Raw.localAt p h.pole) ∧
    ∀ s : ℝ, 0 < s → s ≤ 1 → M.radius*s ≤ 1 → ∃ B : ℝ,
      ∀ (p : Grade.Raw l b cold C A Δ) {I : Type} (u : I → Atlas.Space) (v : Finset I),
        Pressure.Convolution.Raw.Priced p M u s v B

def ticket :=
  if h : ∃ P, Funded l b C A Δ ξ P then h.choose else 1

theorem fund (hf : Fit F) (he : F.ends = b.ends) : Funded l b C A Δ ξ (ticket l b C A Δ ξ) := by
  obtain ⟨D,_,hD⟩ := Patch.Raw.measured l b cold C A Δ hf he
  obtain ⟨E,_,hE⟩ := Mixed.Magnetic.Raw.registration l b cold C A Δ hf he
  have hh : ∃ P, Funded l b C A Δ ξ P := by
    refine ⟨max (fee l b C Δ D ξ) (fee l b C Δ E ξ),?_⟩
    intro M hR hL hm hP
    have hw : cold.val * Mixed.Pocket.surface (width F b) ≤ M.loss := by
      rw [show cold.val = 0 from rfl,zero_mul]
      exact M.loss_pos.le
    have hd := (fee_eq l b C Δ ξ D M hR hL).trans_le ((le_max_left ..).trans hP)
    have hu := (fee_eq l b C Δ ξ E M hR hL).trans_le ((le_max_right ..).trans hP)
    refine ⟨hD M (by rw [hR]; norm_num) hd hm hw,?_⟩
    intro s hs hs' hr
    let c := Mixed.Pocket.farCost (width F b) (height C cold) (slope F cold)
      (Atlas.Gap.allowance*(s^3)⁻¹)
    refine ⟨|c|,fun p _ _ _ => ⟨abs_nonneg _,fun g hg => ?_⟩⟩
    exact ((hE M hu hm hw p hg hs hr).1 hs').trans
      (mul_le_mul_of_nonneg_right (le_abs_self c) (M.price_pos s g).le)
  rw [ticket,dite_eq_left hh]
  exact hh.choose_spec

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane
end
