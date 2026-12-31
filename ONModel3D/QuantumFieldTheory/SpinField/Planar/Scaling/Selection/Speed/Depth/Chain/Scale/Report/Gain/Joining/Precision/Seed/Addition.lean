module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Centered

/-! Localized terms may be added on centered supports. The sum has one
geometric price and pulls back to the sum at every translated support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed

open Network Network.Flow Acceleration
open Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber)
open Precision.Count (Connected)
open scoped Classical NNReal

variable {κ : Type} {F : Frame κ} {u r B C H : ℝ} {η θ : Wide} {X : Finset Site}

namespace Bare

variable (D : Bare F u r X η θ B) (E : Bare F u r X η θ C)

def add : Bare F u r X η θ (B+C) where
  run a j w := D.run a j w + E.run a j w
  one := D.one.trans (le_add_of_nonneg_right (zero_le_one.trans E.one))
  room := D.room
  test a j f := by
    simp only [map_add,_root_.add_apply]
    exact (D.test a j f).add (E.test a j f)
  cost a ha hb j w := by
    refine (norm_add_le _ _).trans ((add_le_add (D.cost a ha hb j w) (E.cost a ha hb j w)).trans ?_)
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left
      (pow_add_pow_le (zero_le_one.trans D.one) (zero_le_one.trans E.one) (Nat.succ_ne_zero _))
      (add_nonneg (Nat.cast_nonneg _) (Start.cost_nonneg _ _))

theorem add_located (hd : D.Located) (he : E.Located) : (D.add E).Located := by
  intro a j w f hf
  simp only [add,map_add,_root_.add_apply,hd a j w f hf,he a j w f hf,zero_add]

namespace Rooted

variable (I : Rooted F u r H η θ B) (J : Rooted F u r H η θ C)

def add : Rooted F u r H η θ (B+C) where
  kernel Y hy h₀ := (I.kernel Y hy h₀).add (J.kernel Y hy h₀)
  located Y hy h₀ := add_located _ _ (I.located Y hy h₀) (J.located Y hy h₀)

theorem add_run (hx : Connected H X) (a : Wide) (j : ℕ) (w : Fiber F u r X) :
    ((I.add J).atSupport X hx).run a j w =
      (I.atSupport X hx).run a j w + (J.atSupport X hx).run a j w := by
  simp only [atSupport,relocate,add,Bare.add,map_add]

end Rooted
end Bare

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
