module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Reference.Wall.Definition
public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Reference.Wall.Input
public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Signal.Result
public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Wall.Power

/-! Strong walls in the genuine periodic reference law. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Reference.Wall

open Filter PhaseDiagram.Threshold

variable {N : ℕ+} {β h : ℝ}

/-- The polynomial wall field preserves every inverse power of the depth for a
transverse pair with one endpoint on the wall. -/
theorem decay (hN : 2 ≤ N.val) (hβ : 0 < β) (hh : 0 ≤ h) (hs : h = 0 → β ∉ divergenceSet N)
    (Q P : ℕ) : Decay N β h Q P := by
  obtain ⟨M,hpower⟩ := ShortArm.Wall.power.{0} Q P
  unfold Decay
  filter_upwards [eventually_ge_atTop 2,hpower,input hN hβ hh hs M] with n hn hp hi r _ hr
  filter_upwards [hi r] with L hL
  refine ⟨hL.1,fun a j haj x hx hd y hy => ?_⟩
  have had := admissible hβ h haj L
  have hb : |(n : ℝ)^Q| ≤ (n : ℝ)^Q := (abs_of_nonneg (by positivity)).le
  exact (hp (Signal.bound had) had.1 haj (card_image hn hr L) hb
    (Signal.mean_bias had (project L x)) (hL.2 a j haj x hx hd)).1 _
      (Finset.mem_image_of_mem _ hy)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Reference.Wall
