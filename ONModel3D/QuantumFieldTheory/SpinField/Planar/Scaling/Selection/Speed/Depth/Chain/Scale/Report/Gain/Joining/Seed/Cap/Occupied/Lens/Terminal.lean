module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Lens.Reserve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Raw.Registration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The second reading always takes place at radius one
eighth. It uses the original fitted frame and the very same
magnetic sample as the first reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Lens

open Network Network.Flow Network.Flow.Mark Spherical
open Spherical.Mixed (Graph)
open Spherical.Mixed.Pocket (itemCost stretchBy farCost)
open Spherical.Mixed.Magnetic (base bound height slope mark width)
open Spherical.Mixed.Magnetic.Raw (globalAt)
open Spherical.Projection.Registration (Model)
open Real (exp)

variable {κ : Type} [Fintype κ] {F : Frame κ} {o : F.Tables}
    {ε ζ : ℝ}

set_option maxHeartbeats 1000000 in
theorem terminal (l : Grade.Gain F o) (b : Book κ) (η : Wide) (C A Δ : ℝ)
    (hf : Fit F) (he : F.ends = b.ends) (h : Reserve F (width F b) ε ζ η) :
    ∃ (m : Model F), m.guard = 16*(F.protect*F.period) ∧ m.radius*(1/8) = 1 ∧
      m.mark = mark l η ∧ m.loss = ε ∧ base l η ≤ m.cost*exp m.loss ∧
      ∃ T ≥ (0:ℝ), ∀ (p : Grade.Raw l b η C A Δ) (g : Graph),
        m.Valid g.point (1/8) Finset.univ g → |globalAt p m g| ≤ T*m.price (1/8) g := by
  obtain ⟨N,_,hN⟩ := Mixed.Magnetic.Raw.registration l b η C A Δ hf he
  let K := width F b
  let X := itemCost F K N (base l η) (bound F Δ) (Mixed.Magnetic.height C η) (mark l η)
    (slope F η) ε (1+16*K*(36*F.period*8))
  have hp : 0 < base l η := zero_lt_one.trans_le (le_max_left _ _)
  have hq : 1 ≤ 16*(F.protect*F.period) := by
    linarith only [hf.protect,le_mul_of_one_le_right hf.pos.le F.period_gt.le]
  let m : Model F := ⟨16*(F.protect*F.period),8,max (base l η) X,mark l η,ε,le_rfl,hq,
    by norm_num,hp.trans_le (le_max_left _ _),Mixed.Magnetic.mark_pos l η,h.positive⟩
  have hs : m.radius*(1/8) = 1 := by change (8:ℝ)*(1/8) = 1; norm_num
  have hc : base l η ≤ m.cost*exp m.loss :=
    (le_max_left _ X).trans (le_mul_of_one_le_right m.cost_pos.le
      (Real.one_le_exp m.loss_pos.le))
  let T := farCost K (Mixed.Magnetic.height C η) (slope F η) (Atlas.Gap.allowance*(((1:ℝ)/8)^3)⁻¹)
  refine ⟨m,rfl,hs,rfl,rfl,hc,|T|,abs_nonneg _,?_⟩
  intro p g hg
  exact ((hN m (le_max_right (base l η) X) le_rfl h.terminal p hg (by norm_num) hs.le).1
    (by norm_num)).trans (mul_le_mul_of_nonneg_right (le_abs_self T) (m.price_pos _ _).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Lens
end
