module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid.Pattern
import Mathlib.Tactic.LinearCombination

/-! Transport the actual contact equation at each order and each input colour. The inverse endpoint sign is exactly the old point colour. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid

open Finset Network Network.Flow
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Mark.Tree (nodes)
open Mark.Orbit (polarity)
open Recovery.Letter.Restart.Symmetry (Group3 point_linear)
open Calibration.Symmetry
open Scaling.Selection.Letter.Period.Magnetic
open scoped Classical
variable {κ : Type} {F : Frame κ} {w v : Flow.Family} {q : Flow.Sphere}
    {n m k : ℕ} {A B : ℝ}
open Network.Flow.Room (tag socket)
open Acceleration.Start
open Contact (End move sign coefficient)
open Mark.Tree (nodes_join)
open Recovery.Letter.Restart.Symmetry (site)
variable {G : Frame κ} {T : Tuning κ} {o : F.Tables} {ℓ : ℕ}
    {g : Group3} {x : Item} {i j : Contact.End G}
set_option maxHeartbeats 1200000
variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {M : Motor F T ℓ o} {W : Flow.Family → ℝ} {E : G.ends = F.ends}

theorem factor_tip (he : G.ends = F.ends) (M : Motor F T ℓ o) (W : Flow.Family → ℝ)
    (j : Fin ℓ) (n : ℕ) (b : Fin 2) (i : Fin G.ends.count) :
    factorAt he M W j n b (.inr i) =
      M.first.form W n * (Contact.dual M).form W (Fin.cast (congrArg Ends.count he) i,b,j) *
        M.soft.form W () := by
  rw [factorAt,Contact.sign,one_mul]
  rfl

theorem Near.factor (h : Near M W) (he : G.ends = F.ends)
    (g : Group3) (j : Fin ℓ) (n : ℕ) (b : Fin 2) (f : Target → ℝ) :
    (∑ i, factorAt he M W j n b i * (multiplier G g i * f (turnLabel g (label G i)))) =
      g.2.sign b * ∑ i, factorAt he M W j n (g.2.perm b) i * f (label G i) := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,mul_add]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [mul_sum,← Equiv.sum_comp g.2.perm
      (fun i => g.2.sign b * (factorAt he M W j n (g.2.perm b) (.inl i) * f (label G (.inl i))))]
    refine sum_congr rfl fun i _ => ?_
    simp only [factorAt,Contact.sign,Contact.move,Contact.point_form,multiplier,label,turnLabel,
      h.leg g i b j]
    linear_combination -(M.zeroth.form W n * g.2.sign b *
      M.near.form W (.inr (g.2.perm i),g.2.perm b,j) * M.soft.form W () *
      f (.inl (g.2.perm i))) * sign_square g i
  have hh := congrArg ((M.first.form W n * M.soft.form W ()) * ·)
    (h.repriced he g b j (fun A => f (.inr A)))
  simp only [factor_tip,multiplier,label,turnLabel]
  rw [mul_left_comm _ (g.2.sign b),mul_sum,mul_sum,mul_sum] at hh
  rw [mul_sum]
  refine Eq.trans (sum_congr rfl fun i _ => ?_) (hh.trans (sum_congr rfl fun i _ => ?_)) <;> ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Rigid
end
