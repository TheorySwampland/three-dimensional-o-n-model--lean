module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Pair.Shell.Range
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform comparison with the common ball at every site of
the physical ring. The price is quadratic in the amplitude and
uses the fixed outer scale for both means. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame

open NonGaussian Real Set Stress.Fixed
open Window.Ramp.Budget.Plan.Scale (State)
open QFTInfra.Foundation (Point)

open Shell (δ)
variable {ν : State} {F : Frame} {B C a q x l u v H G r : ℝ} {g : Primitive.Control}
    {S : Shell F.ν B g} {f ω : Point 2 → ℝ} {z : Site}

def Shell.joint (S : Shell ν B g) (C H G : ℝ) :=
  let U := restoreUnit S.P S.T C S.K H S.σ G S.η S.μ δ
  let M := meanUnit S.P S.T C S.K H S.σ G S.η S.μ δ
  joinCost S.D U U (S.P.A*(64^4*C*S.μ^(-(3+S.η)))) ((8*S.W)^(9/4:ℝ)*S.P.C) M M

namespace Near

variable (h : F.Near S C a q x l u v r H G f ω)

include h

theorem restored (hz : ‖F.position z‖ ≤ 2*r) :
    RadiusBound r (restoreUnit S.P S.T C S.K H S.σ G S.η S.μ δ*a) (-(3/4+S.η))
      (F.changeCost S.P S.T C S.K H S.σ a q x (δ*r) (S.μ*r) +
        B*S.P.magnetic*|F.correction (S.μ*r) z ω| * (δ*r)^(-(3/4:ℝ))) := by
  have hm : S.μ ∈ Ioc (0:ℝ) 1 := ⟨S.fraction.1,S.fraction.2.trans (by unfold δ; norm_num)⟩
  have he := h.chain.count_bound h.radius hm h.range.1 S.small.1 h.rate
    ((exp_le_exp.mpr (by linarith only [h.time] : -x ≤ -(x/8))).trans h.signal) (h.count z hz)
  exact restore_bound h.radius (by unfold δ; constructor <;> norm_num) S.fraction h.rate
    S.small.1 h.signal ((h.source.range 0).1.trans (h.source.range 0).2)
    h.standard.cost S.edge_pos h.holder S.holder.1 he

theorem common (hz : ‖F.position z‖ ∈ Icc r (2*r)) :
    RadiusBound r (S.joint C H G*a^2) (-(15/4+2*S.η))
      |F.pair u v z f ω - F.mean f (F.mask (S.W*r) 0 f (F.interaction z))| := by
  have hm : S.μ ∈ Ioc (0:ℝ) 1 := ⟨S.fraction.1,S.fraction.2.trans (by unfold δ; norm_num)⟩
  have ht := h.range.2.trans h.radius.2
  have ha := h.start_point.scalar_bound h.radius hm h.rate
  have ha' := (ha.left S.P.wall.pos.le).change (mul_assoc _ _ _).symm rfl
  have hw : 0 < S.W := lt_of_lt_of_le (by norm_num) S.wide.2
  have hj := (RadiusBound.scale h.radius.1 (by positivity : 0 ≤ 8*S.W) (9/4)).right
    S.P.field.positive.le
  rw [mul_assoc (8:ℝ)] at hj
  have h₁ := h.single h.at_origin h.first
  have h₂ := h.single hz.2 h.second
  have hM := RadiusBound.constant r ((abs_nonneg _).trans h₁)
  have h₃ := joinCost_bound h.radius S.small.1.le S.separate.pos.le
    (h.restored h.at_origin) (h.restored hz.2) ha' hj hM hM
  rw [joinCost_homogeneous] at h₃
  refine h₃.of_le (abs_nonneg _) ?_
  have hm' := mul_le_mul_of_nonneg_right S.fraction.2 h.radius.1.le
  have hw' := mul_le_mul_of_nonneg_right S.wide.2 h.radius.1.le
  refine (h.separated hz.1).compare (h.chain.slice le_rfl ht) h.ready
    (by rw [← mul_assoc,S.ratio]) (by linarith only [h.gap.2]) S.holder
    h.slow h.time h.inner h.smooth S.edge S.edge_pos h.source
    h.holder ?_ ω h.first h.second h.frame_ready.small ?_ ?_ h₁ h₂
  · intro j hj' y hy
    have hz' : ‖F.position j‖ ≤ 2*r := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at hj'
      rcases hj' with rfl | rfl
      · exact h.at_origin
      · exact hz.2
    exact h.oscillation j hz' y (hy.trans (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right S.fraction.1.le h.radius.2) (by norm_num)))
  · unfold δ at hm'
    linarith only [hm',hz.1,h.radius.1]
  · linarith only [hz.2,h.range.2,hw',h.radius.1]

end Near

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame
end
