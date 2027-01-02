module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Time.Insertion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Gram.Packet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Keep the physical center fixed through a marked limb, but move its lower endpoint down exactly one more long period than the length of its stack. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Current.Price

open Network
open Network.Flow (Frame Sphere)
open Exterior.Measured
open QFTInfra.Foundation (Point)
open scoped Classical
variable {κ : Type} {F : Frame κ} {A : ℝ} {a j : ℤ} {m : ℕ}

theorem sink (F : Frame κ) (ξ : Point 2) (j : ℤ) (m : ℕ) :
    F.sink (m+1) (ξ,F.tone j) = (ξ,F.tone (Time.index F.long j m)) := by
  refine Prod.ext rfl (Subtype.ext ?_)
  change F.ratio.val ^ (-((m+1 : ℕ):ℤ)) * F.period^j =
    F.period^(j-↑(F.long*(m+1)))
  rw [zpow_sub₀ F.period_pos.ne',zpow_natCast,pow_mul,zpow_neg,zpow_natCast,
    div_eq_mul_inv,mul_comm]
  rfl

theorem located (F : Frame κ) (z ξ : Point 2) (a j : ℤ) (m : ℕ) :
    Gram.position (z,F.tone a) (F.sink (m+1) (ξ,F.tone j)) =
      (z + F.period^a • ξ,F.tone (a + Time.index F.long j m)) := by
  rw [sink]
  refine Prod.ext rfl (Subtype.ext ?_)
  exact (zpow_add₀ F.period_pos.ne' a (Time.index F.long j m)).symm

def allowance (F : Frame κ) := 2 + 2*(F.long:ℝ)

theorem allowance_one (F : Frame κ) : 1 ≤ allowance F :=
  one_le_two.trans (le_add_of_nonneg_right (by positivity))

theorem shifted (F : Frame κ) (h : 1 ≤ A) (ha : |(a:ℝ)| ≤ A) (hj : |(j:ℝ)| ≤ A)
    (hm : (m:ℝ) ≤ A) :
    |((a + Time.index F.long j m : ℤ):ℝ)| ≤ allowance F * A := by
  rw [Time.index,Int.cast_add,Int.cast_sub,Int.cast_natCast,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  refine (abs_add_le _ _).trans ((add_le_add ha (abs_sub _ _)).trans ?_)
  rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ F.long*((m:ℝ)+1)),allowance]
  linarith only [hj,mul_le_mul_of_nonneg_left (add_le_add hm h) (Nat.cast_nonneg (α := ℝ) F.long)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Current.Price
end
