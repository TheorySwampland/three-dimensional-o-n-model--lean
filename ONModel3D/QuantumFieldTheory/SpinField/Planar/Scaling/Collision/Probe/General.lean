module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Projection.General
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Evolution.General
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Row

/-! The bound for a remote word uses a price for every negative leg.
Only the chosen returns require comparison with the actual unit.
The power in both expressions is the same number of remote legs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe

open Collision.Ring (Gauge homogeneous)
open Collision.Projection (unitAt)

def heightAt (W : Peak.Windows) (Γ : Gauge) := max 1 (Γ.rate W.r)

def charged (Γ : Gauge) (R : ℝ) (k : ℕ) := Γ.rate R ^ (2*(k+2))

def Ratio (Γ : Gauge) (k : ℕ) (H R : ℝ) : Prop :=
  charged Γ R k ≤ H * unitAt Γ R k

theorem charged_pos (Γ : Gauge) {R : ℝ} (hr : 0 < R) (k : ℕ) : 0 < charged Γ R k :=
  pow_pos (Γ.pos hr) _

theorem ratio_power (Δ : ℝ) (k : ℕ) (R : ℝ) : Ratio (homogeneous Δ) k 1 R := by
  unfold Ratio
  rw [one_mul]
  exact le_rfl

theorem height_power (W : Peak.Windows) (Δ : ℝ) : heightAt W (homogeneous Δ) = height W Δ := rfl

theorem charged_power (Δ : ℝ) : charged (homogeneous Δ) = Projection.unit Δ := rfl

theorem Ratio.mul {Γ : Gauge} {k : ℕ} {H R : ℝ} (h : Ratio Γ k H R) {C : ℝ} (hc : 0 ≤ C) :
    C * charged Γ R k ≤ C * H * unitAt Γ R k :=
  (mul_le_mul_of_nonneg_left h hc).trans_eq (mul_assoc C H _).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe
end
