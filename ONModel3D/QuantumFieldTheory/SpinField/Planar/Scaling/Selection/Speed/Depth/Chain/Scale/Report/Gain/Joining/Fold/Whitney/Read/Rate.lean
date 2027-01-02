module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Read.Budget
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Adjust.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Leaf.Budget
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The accuracy of the sparse comparison pays for two raw normalizers. It is fixed independently of the eventual degree and depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Read

open Filter Finset Real TreeJet WordJet PowerSeries
open scoped Classical Topology

variable {α c D H Z M : ℝ} {k j : ℕ} {p : Budget k}

def precision (c M : ℝ) := 10*(1+c+M)

theorem precision_pos (hc : 0 < c) (hM : 0 < M) : 0 < precision c M := by
  unfold precision
  positivity

def scale (α : ℝ) (k j : ℕ) := Arm.test α k j/exp (α*j)

theorem scale_pos (α : ℝ) (k j : ℕ) : 0 < scale α k j :=
  div_pos (exp_pos _) (exp_pos _)

theorem truncation (hk : D ≤ α*((k:ℝ)+1)) (j : ℕ) :
    ((exp (α*j))⁻¹)^(k+1) ≤ exp (-D*j) := by
  rw [← exp_neg,← exp_natCast_mul,exp_le_exp]
  push_cast
  exact (show ((k:ℝ)+1)* -(α*j) = -(α*((k:ℝ)+1))*j by ring).trans_le
    (mul_le_mul_of_nonneg_right (neg_le_neg hk) (Nat.cast_nonneg _))

structure Rates (p : Budget k) (j : ℕ) (α c M Z H : ℝ) : Prop where
  radius : p.radius = Arm.test α k j
  argument : p.t = scale α k j
  error : p.E = exp (-c*j)
  tail : p.η = exp (-precision c M*j)
  bound : p.M = exp (M*j)
  marker : p.Z = Z
  clip : p.H = 2*H
  smaller : p.Z^2*exp (-(precision c M+1)*j) ≤ p.η

theorem late (ha : 0 < α) (hc : 0 < c) (hM : 0 < M) (hZ : 1 ≤ Z) (hH : 1 ≤ H) :
    ∀ᶠ k : ℕ in atTop, ∀ᶠ j : ℕ in atTop, ∃ p : Budget k, Rates p j α c M Z H := by
  let D := precision c M
  have hD : 0 < D := precision_pos hc hM
  have hs : c < D-2*M := by unfold D precision; linarith
  have hr : 2*(c+M) < D-5*M := by unfold D precision; linarith
  filter_upwards [(tendsto_natCast_atTop_atTop.const_mul_atTop ha).eventually_ge_atTop D]
    with k hk
  have hk' : D ≤ α*((k:ℝ)+1) := (show D ≤ α*(k:ℝ) from hk).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) ha.le)
  filter_upwards [Leaf.absorb ha 2,Leaf.absorb hM (2*H),Leaf.absorb hM (3*Z^2),
    Adjust.save hs (3*((k:ℝ)+1)),Adjust.save hr 5,
    Adjust.save (show D < D+1 by linarith) (Z^2)] with j h₁ h₂ h₃ hv hw hz
  have hh : 3*((k:ℝ)+1)*exp (-D*j)*exp (M*j)^2 ≤ exp (-c*j) := by
    rw [mul_assoc (3*_ : ℝ),← exp_natCast_mul,← exp_add]
    push_cast
    rw [show -D*j+2*(M*j) = -(D-2*M)*j by ring]
    exact hv
  have hu : 5*exp (-D*j)*exp (M*j)^5 ≤ (exp (-c*j)/exp (M*j))^2 := by
    rw [mul_assoc,← exp_natCast_mul,← exp_add,← exp_sub,← exp_natCast_mul]
    push_cast
    rw [show -D*j+5*(M*j) = -(D-5*M)*j by ring,
      show 2*(-c*j-M*j) = -(2*(c+M))*j by ring]
    exact hw
  let p : Budget k :=
    ⟨exp (α*j),scale α k j,exp (-c*j),exp (-D*j),exp (M*j),Z,2*H,
      h₁,scale_pos ..,hZ,by linarith only [hH],h₂,h₃,truncation hk' j,hh,hu,
      exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hD.le) (Nat.cast_nonneg _))⟩
  exact ⟨p,div_mul_cancel₀ _ (exp_pos _).ne',rfl,rfl,rfl,rfl,rfl,rfl,hz⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Read
end
