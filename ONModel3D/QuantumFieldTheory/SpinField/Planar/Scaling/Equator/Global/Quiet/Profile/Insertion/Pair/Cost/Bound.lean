module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Pair.Cost.Growth
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Pair.Shell.Polar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Pair.Shell.Even

/-! Both near-contact constants are at most quadratic in
the source Hölder bound and the local length allowance. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame

open Window.Ramp.Budget.Plan.Scale (State)
open CostGrowth (first second constant)

variable {ν : State} {B : ℝ} {g : Primitive.Control}

theorem fee_growth (P : Pricing ν B) (T : Rate ν) (C K σ : ℝ) :
    CostGrowth 1 (fun H _ => Short.fee P T C K H σ) := by
  unfold Short.fee Short.coefficient Short.band
  exact (((constant 1 _).add (((constant 1 _).add
    ((((first.right _).add (constant 1 _)).left _))).left _)).add (constant 1 _)).right _

theorem restore_growth (P : Pricing ν B) (T : Rate ν) (C K σ η μ δ A : ℝ) :
    CostGrowth 1 (fun H G => restoreUnit P T C K H σ (A*G) η μ δ) := by
  unfold restoreUnit countUnit
  exact ((fee_growth P T C K σ).right _).add
    ((((constant 1 _).add (second.left A)).left _).right _)

theorem mean_growth (P : Pricing ν B) (T : Rate ν) (C K σ η μ δ A : ℝ) :
    CostGrowth 1 (fun H G => meanUnit P T C K H σ (A*G) η μ δ) := by
  unfold meanUnit countUnit
  exact (((constant 1 _).add (fee_growth P T C K σ)).right _).add
    ((((constant 1 _).add (second.left A)).left _).right _)

theorem Shell.joint_growth (S : Shell ν B g) (C A : ℝ) :
    CostGrowth 2 (fun H G => S.joint C H (A*G)) := by
  have hu := restore_growth S.P S.T C S.K S.σ S.η S.μ δ A
  have hm := mean_growth S.P S.T C S.K S.σ S.η S.μ δ A
  dsimp only [joint,joinCost]
  exact ((((hu.left _).mul (hu.add (constant 1 _))).add
    ((constant 1 _).mul hu)).add (constant 2 _)).add (hm.mul hm)

theorem Shell.cost_bound (S : Shell ν B g) (C A : ℝ) :
    ∃ K > (0:ℝ), ∀ R ≥ (1:ℝ), ∀ H G : ℝ, |H| ≤ R → |G| ≤ R →
      S.evenCost C H (A*G) ≤ K*R^2 ∧ max (S.polarCost C H (A*G)) 0 ≤ K*R^2 := by
  have hj := S.joint_growth C A
  have he : CostGrowth 2 (fun H G => S.evenCost C H (A*G)) := by
    dsimp only [evenCost]
    exact hj.add (constant 2 _)
  have hp : CostGrowth 2 (fun H G => S.polarCost C H (A*G)) := by
    dsimp only [polarCost]
    exact (hj.positive.left _).add (constant 2 _)
  obtain ⟨D,hD,hd⟩ := he
  obtain ⟨E,_,he⟩ := hp.positive
  refine ⟨max D E,hD.trans_le (le_max_left ..),fun R hr H G hH hG => ?_⟩
  exact ⟨(le_abs_self _).trans ((hd R hr H G hH hG).trans
    (mul_le_mul_of_nonneg_right (le_max_left ..) (sq_nonneg _))),
    (le_abs_self _).trans ((he R hr H G hH hG).trans
      (mul_le_mul_of_nonneg_right (le_max_right ..) (sq_nonneg _)))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame
