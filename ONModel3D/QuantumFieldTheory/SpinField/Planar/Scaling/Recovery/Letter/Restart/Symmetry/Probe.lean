module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Symmetry.Space
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Pack.Probe
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! Choose the calibration probe invariant under the whole
spatial group, then transport it to the actual auxiliary grid. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart.Symmetry

open Critical QFTInfra.Foundation Scaling Layer.Match Metric
open Stress.Multiple.Expansion.Window (placeTest_apply)

def Invariant (ψ : RealTest) : Prop := ∀ g x, ψ (point g x) = ψ x

def digit (g : Space) (n : ℕ) : Equiv.Perm ↥(box n) := (site g).subtypeEquiv (site_box g n)

def Arranged {n : ℕ} (f : ↥(box n) → RealTest) : Prop :=
  ∀ g j x, f (digit g n j) (point g x) = f j x

theorem probe {μ : FieldLaw 2} (hμ : IsNondegenerate μ) :
    ∃ ψ : RealTest, Pack.Probe μ ψ ∧ Invariant ψ := by
  let b : ContDiffBump (0 : Point 2) := ⟨1/8,1/4,by norm_num,by norm_num⟩
  let u := fun x => ∑ g : Space, b (point g x)
  have hz (x : Point 2) (hx : 1/4 ≤ ‖x‖) : u x = 0 := by
    refine Finset.sum_eq_zero fun g _ => b.zero_of_le_dist ?_
    rw [dist_zero_right,← point_linear_apply,(point_linear g).norm_map]
    exact hx
  have hK : HasCompactSupport u := by
    refine (isCompact_closedBall 0 (1/4:ℝ)).of_isClosed_subset (isClosed_tsupport u)
      (closure_minimal ?_ isClosed_closedBall)
    intro x hx
    rw [mem_closedBall,dist_zero_right]
    exact le_of_not_gt fun hf => hx (hz x hf.le)
  have hd : ContDiff ℝ (⊤ : ℕ∞) u := ContDiff.sum fun g _ =>
    b.contDiff.comp (point_linear g).contDiff
  let f : RealTest := hK.toSchwartzMap hd
  have hp : 0 < f 0 := by
    change 0 < ∑ g : Space, b (point g 0)
    refine Finset.sum_pos (fun g _ => ?_) Finset.univ_nonempty
    rw [← point_linear_apply,map_zero,b.one_of_mem_closedBall (mem_closedBall.mpr
      (by rw [dist_self]; exact b.rIn_pos.le))]
    exact one_pos
  have hn : f ≠ 0 := fun he => hp.ne' (congrArg (fun v : RealTest => v 0) he)
  have hs : 0 < Pack.second μ f := hμ.2 0 f hn
  let a := (Real.sqrt (Pack.second μ f))⁻¹
  have ha : 0 < a := inv_pos.mpr (Real.sqrt_pos.mpr hs)
  refine ⟨a • f,⟨mul_pos ha hp,fun x => mul_nonneg ha.le
    (Finset.sum_nonneg (s := Finset.univ) fun g _ => b.nonneg' (point g x)),?_,?_,?_⟩,?_⟩
  · exact hK.comp_left (g := fun y => a * y) (mul_zero _)
  · exact fun x hx => (congrArg (a * ·) (hz x hx)).trans (mul_zero a)
  · unfold a
    rw [Pack.second_smul,inv_pow,Real.sq_sqrt hs.le,inv_mul_cancel₀ hs.ne']
  intro g x
  refine congrArg (a * ·) (show u (point g x) = u x from ?_)
  unfold u
  rw [← Equiv.sum_comp (Equiv.mulRight g) (fun h => b (point h x))]
  refine Finset.sum_congr rfl fun h _ => ?_
  change _ = b (point (h*g) x)
  rw [map_mul]
  rfl

theorem grid_move (g : Space) (n : ℕ) (j : ↥(box n)) :
    Pack.grid n (digit g n j) = point g (Pack.grid n j) := by
  unfold Pack.grid
  rw [← point_linear_apply,map_smul,point_linear_apply,← embed_site]
  rfl

theorem arranged {ψ : RealTest} (hp : Invariant ψ) (n : ℕ) (Δ : ℝ) (s : Spacing) :
    Arranged (Pack.auxiliary n Δ s ψ) := by
  intro g j x
  rw [Pack.auxiliary,Pack.auxiliary,placeTest_apply,placeTest_apply,grid_move]
  refine congrArg (s.val ^ (Δ - 3) * ·) (Eq.trans ?_ (hp g _))
  refine congrArg ψ ?_
  apply (Dilation.space s).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  let y := (Dilation.space s).symm (x - Pack.grid n j)
  have he : s.val • y = x - Pack.grid n j := (Dilation.space s).apply_symm_apply _
  change _ = s.val • point g y
  rw [← point_linear_apply,← point_linear_apply,← point_linear_apply,← map_smul,
    he,map_sub]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart.Symmetry
end
