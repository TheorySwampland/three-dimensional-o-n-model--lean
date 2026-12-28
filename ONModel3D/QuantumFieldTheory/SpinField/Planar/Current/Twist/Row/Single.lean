module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Limit
import ONModel3D.StatisticalMechanics.Stiffness.Compact.Local

/-! The local experiment for screening is the single-root comparison
of `twoleg/jump.md` (1), restricted to a periodic graph with a hole
in a constant field and a first entrance vertex. A larger averaging
box is allowed on the right. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row

open MeasureTheory Filter NonGaussian Threshold StatisticalMechanics
open PhaseDiagram.Threshold (Side Cube project)
open FixedCenter.Large.Response (level)
open Current.Field (rotor magnet)

variable {P : Side} {h m K X C δ : ℝ} {L t : ℕ}

def single (P : Side) (hh : 0 ≤ h) (L t : ℕ) (m K X : ℝ) : Prop :=
  let R := rotor P hh
  ∀ z : Cube P, let S := ball ((L+1)*t) z
    ∀ y ∈ S, Edge R S y → ∀ q, Fresh S q → ∀ n,
      X * touch (hole R (ball (L*t) z)) (ball t z) n y q ≤
        K * m * ((hole R (ball (L*t) z)).Z q * ∑ v ∈ S, Bridge.response R.base q y v)

def SingleRoot (ν : ProbabilityMeasure (SpinConfiguration 2)) : Prop :=
  ∃ L : ℕ, ∃ K : ℝ, 0 < K ∧
    ∀ t : ℕ, 1 ≤ t → ∀ h : ℝ, ∀ hh : 0 < h, ∀ m : ℝ, 0 < m →
      m^2 ≤ boxDensity ν t → ∀ᶠ P : Side in atTop,
        level (N := 2) betaChi (project P) 0 h ≤ m →
          single P hh.le L t m K (boxSum ν t)

def volume (L : ℕ) : ℝ := (2*(L+1:ℝ)+1)^3

def factor (L : ℕ) : ℝ := Real.exp (2 * volume L)

theorem volume_pos (L : ℕ) : 0 < volume L := by unfold volume; positivity

theorem volume_ge (L : ℕ) : 1 ≤ volume L :=
  one_le_pow₀ (le_add_of_nonneg_left (by positivity))

theorem ball_size (ht : 1 ≤ t) (z : Cube P) :
    ((ball ((L+1)*t) z).card : ℝ) ≤ volume L * (t:ℝ)^3 := by
  refine (Nat.cast_le.mpr (ball_upper _ _)).trans ?_
  simpa only [volume,Nat.cast_add,Nat.cast_one] using Stiffness.Compact.box_card_le (L+1) ht

theorem ball_mono {r s : ℕ} (z : Cube P) (hrs : r ≤ s) : ball r z ⊆ ball s z :=
  fun _ hy => mem_ball.mpr ((mem_ball.mp hy).trans hrs)

theorem single.to_local (hh : 0 < h) (ht : 1 ≤ t)
    (hm : 0 ≤ m) (hm' : level (N := 2) betaChi (project P) 0 h ≤ m)
    (hw : (t:ℝ)^3 * h * m ≤ 2) (hK : 0 ≤ K) (hX : 0 < X)
    (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (h₁ : factor L * K * m * 2 ≤ C * h * X)
    (h₂ : factor L * K * m^2 * (volume L * (t:ℝ)^3) ≤ δ * X)
    (hs : single P hh.le L t m K X) : localBound P hh.le t L (1+C) δ := by
  intro z
  let R := rotor P hh.le
  have hd : 0 < factor L := Real.exp_pos _
  have hA := ball_mono z (Nat.mul_le_mul_right t (Nat.le_succ L))
  have hB := ball_mono z (Nat.le_mul_of_pos_left t (Nat.succ_pos L))
  have hu (y : Cube P) : R.moment y 1 ≤ m := (magnet_one P hh.le y).le.trans hm'
  have hv := ball_size (L := L) ht z
  refine bridge hX hd.le hK hm hC hδ h₁
    ((mul_le_mul_of_nonneg_left hv (by positivity)).trans h₂)
    (R := R) (fun _ => rfl) hu hA hB ?_ (hs z) 0
  apply Real.exp_le_exp.mpr
  refine (Finset.sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left (hu y) hh.le)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (Finset.card_le_card hA)).trans hv)
    (mul_nonneg hh.le hm)).trans ?_
  have hp := mul_le_mul_of_nonneg_left hw (volume_pos L).le
  linarith only [hp]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row
end
