module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Flat.Insertion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Result

/-! The support size fixes the intermediate prices. Each
stage uses matching prices on the two translates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start

open Filter
open scoped Topology


open MeasureTheory Network Network.Flow
open QFTInfra.Foundation (Point)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Network.Flow.Slot (price price_pos Mass Local ValidLocal)
open Letter.Period.Magnetic (N)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u v r s : ℝ} {X Y : Finset Site} {n : ℕ}
open Letter.Period.Magnetic.Placement (translate translate_price center_shift last_shift
  first_shift hole_shift measurable_translate stack empty)
open Critical (Spacing)
variable {z : Site}
open Support (Carrier Fiber Space displace slide)
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {η θ : Wide} {B : ℝ} {k l m : ℕ} {X' Y' : Finset Site}
namespace Insertion

variable {e : Register.shift z X = Y} {D : Insertion F u r X η θ B} {E : Insertion F u r Y η θ B}

theorem relax_slide (e : Register.shift z X = Y) (D : Insertion F u r X η θ B)
    (E : Insertion F u r Y η θ B) (n k : ℕ) (μ : N (Token F u r X)) :
    (E.operation n).relax k (relay e μ) = relay e ((D.operation n).relax k μ) := by
  simp only [operation,shift_size e]
  exact pass_slide e D E _ μ

theorem Covariant.insert_slide (h : Covariant e D E) (n k i : ℕ) (μ : N (Token F u r X)) :
    (E.operation n).insert k i (relay e μ) = relay e ((D.operation n).insert k i μ) := by
  have he := congrArg (max n) (shift_size e)
  simp only [operation]
  by_cases hk : k < max n X.card
  · rw [dite_eq_left (hk.trans_eq he),dite_eq_left hk]
    suffices ∀ (m m' : ℕ) (hm : m = m') (hx : X.card ≤ m) (hy : Y.card ≤ m')
        (hk : k < m), (E.channel hy (hk.trans_eq hm) i).push (relay e μ) =
          relay e ((D.channel hx hk i).push μ) from
      this _ _ he _ _ hk
    rintro m _ rfl hx hy hk
    exact h.channel_slide hx hy hk i μ
  have hk' : ¬ k < max n Y.card := he ▸ hk
  rw [dite_eq_right hk',dite_eq_right hk,_root_.zero_apply,_root_.zero_apply,map_zero]

theorem read_slide (e : Register.shift z X = Y) (D : Insertion F u r X η θ B)
    (E : Insertion F u r Y η θ B) (S : Source F u r θ V)
    (n k : ℕ) (μ : N (Token F u r X)) :
    (E.recipe S).read n k (relay e μ) = displace e ((D.recipe S).read n k μ) := by
  have he := congrArg (max n) (shift_size e)
  simp only [recipe,ContinuousLinearMap.comp_apply,relay_select]
  suffices ∀ (m m' : ℕ) (hm : m = m'),
      drop F u r Y (width_lower E.room m' k) (displace e (select F u r X μ)) =
        displace e (drop F u r X (width_lower D.room m k) (select F u r X μ)) from this _ _ he
  rintro m _ rfl
  exact drop_displace e _ _

end Insertion


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start
end
