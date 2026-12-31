module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Aligned.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Recipe

/-! The cardinal cutoff, width and final projection commute with the same
translation at every order of the marked recursion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed

open MeasureTheory Network Network.Flow Acceleration
open Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Space slide displace measurable_slide)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r B : ℝ} {X Y : Finset Site} {z : Site}
    {η θ : Wide} {n k l m : ℕ}

open Acceleration.Start (shift_size Source drop drop_displace width_lower)

namespace Bare
variable {e : Register.shift z X = Y} {D : Bare F u r X η θ B} {E : Bare F u r Y η θ B}

theorem relax_slide (e : Register.shift z X = Y) (D : Bare F u r X η θ B)
    (E : Bare F u r Y η θ B) (n k : ℕ) (μ : N (Mark F u r X)) :
    (E.operation n).relax k (transmit e μ) = transmit e ((D.operation n).relax k μ) := by
  simp only [operation,shift_size e]
  exact pass_slide e D E _ μ

theorem Covariant.insert_slide (h : Covariant e D E) (n k i : ℕ) (μ : N (Mark F u r X)) :
    (E.operation n).insert k i (transmit e μ) = transmit e ((D.operation n).insert k i μ) := by
  have he := congrArg (max n) (shift_size e)
  simp only [operation]
  by_cases hk : k < max n X.card
  · rw [dite_eq_left (hk.trans_eq he),dite_eq_left hk]
    suffices ∀ (m m' : ℕ) (hm : m = m') (hx : X.card ≤ m) (hy : Y.card ≤ m')
        (hk : k < m), (E.channel hy (hk.trans_eq hm) i).push (transmit e μ) =
          transmit e ((D.channel hx hk i).push μ) from this _ _ he _ _ hk
    rintro m _ rfl hx hy hk
    exact h.channel_slide hx hy hk i μ
  have hk' : ¬ k < max n Y.card := he ▸ hk
  rw [dite_eq_right hk',dite_eq_right hk,_root_.zero_apply,_root_.zero_apply,map_zero]

theorem read_slide {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (e : Register.shift z X = Y) (D : Bare F u r X η θ B) (E : Bare F u r Y η θ B)
    (S : Source F u r θ V) (n k : ℕ) (μ : N (Mark F u r X)) :
    (E.recipe S).read n k (transmit e μ) = displace e ((D.recipe S).read n k μ) := by
  have he := congrArg (max n) (shift_size e)
  simp only [recipe,ContinuousLinearMap.comp_apply,project_slide]
  suffices ∀ (m m' : ℕ) (_ : m = m'),
      drop F u r Y (width_lower E.room m' k) (displace e (project F u r X μ)) =
        displace e (drop F u r X (width_lower D.room m k) (project F u r X μ)) from this _ _ he
  rintro m _ rfl
  exact drop_displace e _ _

end Bare

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
