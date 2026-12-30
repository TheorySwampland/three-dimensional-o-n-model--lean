module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Stair.Flatten
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Stair.Mass
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The mean of a nonnegative probe on fine odd grids has a common positive approximation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Label

open Filter StatisticalMechanics Finset Critical
open Stress.Fixed.Construction.Mesh.Root.Block (width index)
open Recovery.Layer.Band.Tree (combine)
open Recovery.Layer.Match

def mean (ψ : RealTest) (l : ℕ) : ℝ :=
  (∑ x ∈ box l, ψ (Stair.point l x)) / (box l).card

theorem volume_pos (l : ℕ) : 0 < ((box l).card : ℝ) :=
  Nat.cast_pos.mpr (card_pos.mpr ⟨0,mem_box_norm.mpr (by simp)⟩)

theorem mean_mul (ψ : RealTest) (l : ℕ) :
    mean ψ l * (box l).card = ∑ x ∈ box l, ψ (Stair.point l x) :=
  div_mul_cancel₀ _ (volume_pos l).ne'

private theorem copied (ψ : RealTest) (m l : ℕ) :
    (∑ x ∈ box (combine m l), ψ (Stair.point m (index 0 l x))) =
      mean ψ m * (box (combine m l)).card := by
  have hcard : ((box (combine m l)).card:ℝ) = (box m).card * ((box l).card:ℝ) := by
    simpa using Stair.box_sum m l (fun _ => (1:ℝ))
  rw [Stair.box_sum,hcard,← mul_assoc,mean_mul,mul_comm,Finset.mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl fun d hd => by rw [Stair.index_add l k hd]

private theorem close_refinement (ψ : RealTest) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, ∀ l, |mean ψ m - mean ψ (combine m l)| ≤ ε := by
  filter_upwards [Stair.approximate ψ he] with m hm l
  apply le_of_mul_le_mul_right _ (volume_pos (combine m l))
  conv_lhs => rhs; rw [← abs_of_pos (volume_pos (combine m l))]
  rw [← abs_mul,sub_mul,← copied,mean_mul,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (hm l)).trans_eq ?_)
  rw [sum_const,nsmul_eq_mul,mul_comm]

theorem stable_mean {ψ : RealTest} (h₀ : 0 < ψ 0) (hn : ∀ x, 0 ≤ ψ x)
    {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ a > (0:ℝ), ∃ l₀ : ℕ, ∀ l, l₀ ≤ l → |mean ψ l - a| ≤ a*ζ := by
  obtain ⟨b,hb,_,hm⟩ := Stair.mass h₀ hn
  obtain ⟨l₀,h⟩ := eventually_atTop.mp
    ((close_refinement ψ (show 0 < b*ζ/2 by positivity)).and (eventually_ge_atTop 1))
  have ha : b ≤ mean ψ l₀ :=
    (le_div_iff₀ (volume_pos l₀)).mpr (hm l₀ (h _ le_rfl).2)
  refine ⟨mean ψ l₀,hb.trans_le ha,l₀,?_⟩
  intro l hl
  have hu := (h _ hl).1 l₀
  have hv := (h _ le_rfl).1 l
  rw [show combine l₀ l = combine l l₀ by unfold combine width; ring,abs_sub_comm] at hv
  refine (abs_sub_le _ (mean ψ (combine l l₀)) _).trans ?_
  exact (add_le_add hu hv).trans (by linarith only [mul_le_mul_of_nonneg_right ha hζ.le])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Label
end
