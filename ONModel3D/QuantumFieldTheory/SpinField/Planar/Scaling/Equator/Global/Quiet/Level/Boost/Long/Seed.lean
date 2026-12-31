module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Long.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Long.Chain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The first increment creates a plateau long enough to place
the first pivot. It fits directly in one equatorial display. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Long

open Set Real Metric Biarc
open Refined.Cell (Seam)
open Strong.Opening (frameCharge)
open Strong.Hinge (arc Paid)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {ξ : ℝ → H} {x : H} {f : Frame} {c a s p m w r u : ℝ}
    {A B J : Set ℂ} {z : ℂ}

local notation "𝓜" => planeNet G.net

theorem increment (hj : IsOpen J) (hr : Seam 𝓜 (frontier J))
    (h : frameCharge x 𝓜 A J ((B ∩ J) \ closure A) ≤ ENNReal.ofReal u) :
    Increment x 𝓜 J A B (ENNReal.ofReal u) :=
  ⟨J,Subset.rfl,hj,hr,sdiff_subset.trans inter_subset_right,h⟩

namespace Size

variable (h : Size c a s w p m)
include h

theorem seed_near (hg : Guide f (start c a s) 0 1)
    (hz : z ∈ (profile (start c a s) (start c a s+10^7*p) w m ∩ room c a s) \ closure {z : ℂ | z.im < 0}) :
    z ∈ f.disk (s/100/1000000) ∧ f.score 0 (stereo z) ∈ Icc (-w) 0 := by
  have hh := (h.window hz.1.2).2.2
  have hp : 0 < stereo z 1 := by linarith only [hh]
  have hn : 0 ≤ stereo z 2 :=
    le_of_not_gt fun ht => hz.2 (subset_closure ((stereo_sign z).mp ht))
  obtain ⟨ht,hl,hr⟩ := (mem_below.mp
    (show stereo z ∈ (patch (start c a s) (start c a s+10^7*p) w m).below from hz.1.1)).resolve_left hn.not_gt
  have hx : stereo z 2 ≤ w := ht.le.trans
    (mul_le_of_le_one_right h.thickness.le (abs_le.mp (coord (stereo_unit z) 1)).2)
  have h₁ := pos_of_mul_pos_right (hn.trans_lt hl) h.rising.le
  have h₂ : run (start c a s) (stereo z) ≤ 10^7*p := by
    rw [run_shift] at hr
    have he : run (start c a s) (stereo z) < 10^7*p*stereo z 1 := by
      by_contra! he
      exact (hn.trans_lt hr).not_ge (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr h.rising.le) (sub_nonneg.mpr he))
    exact he.le.trans (mul_le_of_le_one_right (mul_pos (by norm_num) h.small).le
      (abs_le.mp (coord (stereo_unit z) 1)).2)
  refine ⟨?_,hg.score hx h.thickness,le_of_not_gt ?_⟩
  · have hi := hg.near hp
    rw [abs_of_pos h₁,zero_mul,sub_zero,abs_of_nonneg hn,stereo_unit,sub_self,abs_zero] at hi
    change ‖stereo z-f.base‖ < s/100/1000000
    linarith only [hi,h₂,hx,h.pitch,h.narrow,h.small]
  intro he
  have ha : z ∈ arc f 0 := he
  rw [hg.equator] at ha
  exact hz.2 (subset_closure ha)

theorem seed (m₀ : Seamless 𝓜) (hr : Corner.Rotations G ξ)
    (hp : Paid x 𝓜 (s/100) w 0 u) :
    Increment x 𝓜 (room c a s) {z | z.im < 0}
      (profile (start c a s) (start c a s+10^7*p) w m) (ENNReal.ofReal u) := by
  have hx : c-a-s/2 ∈ Icc (c-a-s/2) (c+a+s/2) :=
    ⟨le_rfl,by linarith only [h.span.1,h.depth.1]⟩
  obtain ⟨o,ho⟩ := make ((axis_bound h.endpoints.1).trans (by norm_num))
    (show |(0:ℝ)| ≤ 1/2 by norm_num) (show (1:ℝ)^2 = 1 by norm_num)
  refine increment (opened _ _ _) (rim m₀ hr _ _ _ _) ?_
  refine hp.apply (f := o) ⟨ho.anchor,opened _ _ _,?_,((profile_open _ _ _ _).inter
    (opened _ _ _)).sdiff isClosed_closure,fun _ hz => (h.seed_near ho hz).1,
    fun _ hz => (h.seed_near ho hz).2⟩ ?_
  · intro z hz
    have hh := mem_ball.mp (ho.contains (h.local_bound hx)
      (show s/100 ≤ 1/100 by linarith only [h.depth.2]) hz)
    rw [dist_eq_norm] at hh
    exact h.inside_room hx (by linarith only [hh,h.depth.1])
  rw [ho.equator]

end Size
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Long
end
