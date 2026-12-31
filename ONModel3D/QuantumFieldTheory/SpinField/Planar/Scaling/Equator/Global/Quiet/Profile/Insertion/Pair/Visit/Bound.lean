module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Pair.Visit.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Direct shell and inner-tail estimates for a source on a
visit. The constants have no dependence on the radius or mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame

open NonGaussian Real Set Stress.Fixed
open Window.Ramp.Budget.Plan.Scale (State)
open QFTInfra.Foundation (Point)

open Critical Filter Rigid.Special.WallFilter
open Shell (δ)
open scoped Topology

variable {ν : State} {F : Frame} {B C a q l u H G p r d M T L : ℝ}
    {g : Primitive.Control} {S : Shell F.ν B g} {f ω : Point 2 → ℝ}
    {Y : ℝ → FieldLaw 2} {O : Set (FieldLaw 2)}

open MeasureTheory

namespace PairWindow

variable (h : F.PairWindow S M a q l C p L) (hf : F.PairSource S M p H G f ω)
    {z : Site}

include h hf

theorem even (hl : l ≤ u) (hu : u ≤ S.μ*r) (hw : S.W*r ≤ 1/8)
    (hz : ‖F.position z‖ ∈ Icc r (2*r)) :
    |F.pair u l z f ω - ∫ σ, F.interaction z σ ∂F.ν.toMeasure| ≤
      S.evenCost g.cost H (C*G) * a^2 * r^(-5+S.η) :=
  (h.near hf hl hu hw).even hz

theorem sum (hl : l ≤ u) (hu : u ≤ S.μ*r) (hd : r ≤ d) (hw : S.W*d ≤ 1/8)
    (hg : Primitive.Access g F.ν Y O T)
    (ht : T ≤ L) (hY : ∀ y ∈ Icc L F.t, Y y ∈ O)
    {n : ℕ} {W : Site → ℝ} (hW : F.RadialWindow n r d W) (i : Fin 3) :
    |∑ z ∈ box n, F.ringMoment W i z * F.pair u l z f ω| ≤
      (max (S.polarCost g.cost H (C*G)) 0 * a^2) * dyadicCost S.η * d^S.η := by
  have hi := h.interior hl hu
  have hp := pos_of_mul_pos_right (h.ready.positive.trans_le hi.second) S.fraction.1.le
  have ht' := hi.second.trans (mul_le_of_le_one_left hp.le
    (S.fraction.2.trans (by unfold δ; norm_num : δ ≤ 1)))
  exact (h.near hf hl (hi.mono hd).first hw).sum hi hp hd h.scalar hg ht
    (h.initial.trans ht') hY hW i

theorem cut_sum (hl : l ≤ u) (hu : u ≤ S.μ*r) (hd : r ≤ 4*d) (hw : S.W*(4*d) ≤ 1/8)
    (hg : Primitive.Access g F.ν Y O T) (ht : T ≤ L) (hY : ∀ y ∈ Icc L F.t, Y y ∈ O)
    {R : ℝ} (hR : d ≤ R) (i : Fin 3) :
    |∑ z ∈ box (F.extent R), F.ringMoment
      (fun y => cut d (F.position y) * (1-cut r (F.position y))) i z * F.pair u l z f ω| ≤
      (max (S.polarCost g.cost H (C*G)) 0 * a^2) * dyadicCost S.η * (4*d)^S.η := by
  have hr := pos_of_mul_pos_right (h.ready.positive.trans_le (hl.trans hu)) S.fraction.1.le
  exact h.sum hf hl hu hd hw hg ht hY (radial_cut F hr (by linarith only [hr,hd]) hR) i

end PairWindow

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame
end
