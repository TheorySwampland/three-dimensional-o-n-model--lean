module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane.Obligation
import Mathlib.Tactic.NormNum

/-! Produce the bilinear measurement on both retained high tables using the previously chosen quotation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane

open Network Network.Flow MeasureTheory Critical Spherical
open QFTInfra.Foundation (Point)
open Mixed (Graph)
open Mixed.Magnetic (mark)
open Slot (Mass Local price point)
open Lens (Away light View linked)
open Letter.Period.Magnetic.Initial (Tested)
open Real (exp)
open scoped Classical

variable {κ : Type} [Fintype κ] {F G : Frame κ} {o : F.Tables} {l : Grade.Gain F o}
    {b d U r C A Δ ζ K : ℝ} {c : Point 2} {M : Projection.Registration.Model F}
    {s : Mark.Book κ} {η η₀ θ : Wide}
    (p : Grade.Raw l s η C A Δ) (v : View F c r)

open Quote (thin fineLoss fineLoss_pos)

theorem functional {ξ P : ℝ} (p : Grade.Raw l s cold C A Δ)
    (hP : Covers l s C A Δ ξ P) (hb : b < 1/2) (hp : 2*M.guard ≤ G.protect)
    (he : F.ratio.val = G.ratio.val) (ht : F.period = G.period)
    (hg : 16*(boundary F*F.period) ≤ M.guard) (h₁ : P ≤ M.cost) (h₂ : M.cost ≤ G.cost)
    (hu : 0 < boundary F) (hm : M.mark = mark l (thin F s ξ))
    (h : 32^3 * fineLoss F ξ + (thin F s ξ).val ≤ θ.val) :
    ∃ ψ : Mass G b →L[ℝ] Mass G b →L[ℝ] ℝ,
      (∀ z, Tested (ψ.flip z)) ∧ (∀ z, Tested (ψ z)) ∧
      ∀ x y, ψ (point θ x) (point θ y) = row p v (margin F (boundary F) r) (x,y) := by
  obtain ⟨B,hB,hc⟩ := hP
  have h₃ : mark l cold ≤ M.mark := by
    rw [hm]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (thin F s ξ).nonneg)
      (div_pos (markPrice_pos F.ratio.property) (zero_lt_one.trans_le l.one)).le
  have hr : r ≤ 2 := v.small.trans ((Lens.margin_le _).trans (by norm_num))
  exact integrate_of_bound (measurable_row _ _ _)
    (pair_cost p v hb hp he ht h₂ hu hm (fineLoss_pos F ξ) h
      (mul_pos (zero_lt_one.trans_le hB) (Real.exp_pos _)).le (hc M hg h₁ h₃ p v hr))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Plane
end
