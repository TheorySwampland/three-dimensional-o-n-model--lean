module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Arm.Step
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Uniform geometric conditions on the placement unit. A parent
within twice the coarse spacing always has room for the new chain
and the inherited family. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

open Network Network.Flow
open Mixed (Graph)
open Letter.Period.Magnetic (N)

namespace Registration

variable {κ : Type} {F : Frame κ} {I J : Type} {n b : ℕ}
    {L D A p B s H r σ : ℝ}


open Critical (Spacing)
open Atlas (Space)
open QFTInfra.Foundation (Point radius)

namespace Arm

variable {v w : Space} {a : Spacing} {g : Graph}

variable {M : Model F} {τ : ℝ} {u : I → Space} {q : J → Space} {x : I} {y : J}

variable {K : ℝ}

structure Geometry (M : Model F) (K : ℝ) : Prop where
  large : 4 ≤ M.radius
  long : 2 ≤ F.ratio.val
  pos : 0 < K
  surround : 2*M.radius*M.guard < K*F.ratio.val
  fit : 2*M.guard*K ≤ M.radius*F.ratio.val

def firstRadius (F : Frame κ) (s K : ℝ) (hs : 0 < s) (hk : 0 < K) : Spacing :=
  ⟨K*s*F.ratio.val,mul_pos (mul_pos hk hs) F.ratio.property⟩

def physical (h : Geometry M K) (hw : Anchor w) (hs : 0 < s)
    (hr : r = F.ratio.val^(n+1)*s) (hh : M.radius*r ≤ 1) (hd : dist w v ≤ 2*r)
    (ht : ∃ j : ℤ, K*s = F.period^j) :
    Step M w v s r (firstRadius F s K hs h.pos) n := by
  have hg : 0 < M.guard := zero_lt_one.trans_le M.guard_pos
  have hB : 0 < F.ratio.val := F.ratio.property
  have hR := M.radius_pos
  have hp : 0 < r := hr.symm ▸ mul_pos (pow_pos hB _) hs
  have hl : 2*s ≤ r := by
    rw [hr]
    refine mul_le_mul_of_nonneg_right (h.long.trans ?_) hs.le
    simpa only [pow_one] using pow_le_pow_right₀ F.ratio_ge (Nat.le_add_left 1 n)
  have hk := h.pos
  have hm : M.radius*s < hw.factor*(K*s*F.ratio.val/M.guard) := by
    rw [← mul_div_assoc,lt_div_iff₀ hg]
    have hf : 1/2 ≤ hw.factor := hw.half
    linarith only [mul_lt_mul_of_pos_right h.surround hs,
      mul_le_mul_of_nonneg_right hf (show 0 ≤ K*s*F.ratio.val by positivity)]
  have ha (k : ℕ) (he : n = k+1) :
      2*(M.guard*(hw.factor*(K*s*F.ratio.val*F.ratio.val^k))) ≤ M.radius*r := by
    have ha' := mul_le_mul_of_nonneg_right h.fit (mul_pos hs (pow_pos hB (k+1))).le
    rw [hr,he,pow_succ,pow_succ]
    rw [pow_succ] at ha'
    linarith only [ha',mul_le_mul_of_nonneg_right hw.upper
      (show 0 ≤ M.guard*(K*s*F.ratio.val*F.ratio.val^k) by positivity)]
  have he : 4*r ≤ M.radius*r := mul_le_mul_of_nonneg_right h.large hp.le
  refine ⟨hw,hs,hr,?_,?_,hm,?_,?_,?_⟩
  · obtain ⟨j,hj⟩ := ht
    refine ⟨j+F.long,?_⟩
    change K*s*F.ratio.val = _
    rw [hj,zpow_add₀ F.period_pos.ne',zpow_natCast]
    rfl
  · rw [← mul_div_assoc] at hm
    have hv := (lt_div_iff₀ hg).mp hm
    have hu := mul_le_mul_of_nonneg_left M.guard_pos (mul_pos hR hs).le
    change s < hw.factor*(K*s*F.ratio.val)
    linarith only [hu,hv,hs,mul_le_mul_of_nonneg_right h.large hs.le]
  · intro k hk
    change M.guard*(hw.factor*(K*s*F.ratio.val*F.ratio.val^k)) ≤ 1
    linarith only [ha k hk,hh]
  · linarith only [he,hd,mul_le_mul_of_nonneg_left hl hR.le]
  intro k hk
  change dist w v + M.guard*(hw.factor*(K*s*F.ratio.val*F.ratio.val^k)) ≤ _
  linarith only [ha k hk,he,hd]

end Arm


end Registration

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
