module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Prepared
import Mathlib.Tactic.Linarith

/-! The wired rate assumptions are genuine finite graph inequalities.
They make no reference to the choice of the ambient free volume.
The smallness for both trial and current wall comes from one threshold. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay

open MeasureTheory StatisticalMechanics LayerBridge.Surface
open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)
open Plan.Scale

variable {ν μ η : State} {o : Site} {T J : Finset Site} {α C K N h x b : ℝ} {r l d s p : ℕ}
open PhaseDiagram
open NonGaussian.Qualification (amplitude)
open NonGaussian.Threshold (axial_antitone)
open Angle (graph dipole harmonic_eq)

/-- Aligned harmonic on the graph with the two ends separately wired. -/
def tau (C D : Finset Site) (n : ℕ) :=
  let g := graph C (D \ C) betaChi_pos.le
  XY.fourier g.charge g.coupling (dipole (D \ C) ^ n)

theorem harmonic_tau (μ : State) {C D : Finset Site} (h : C ⊆ D) (n : ℕ) :
    harmonic betaChi μ D C n = tau C D n := by
  have hd : Disjoint C (D \ C) := Finset.disjoint_sdiff
  simpa only [tau, Finset.union_sdiff_of_subset h] using harmonic_eq betaChi_pos.le μ hd n

/-- The factor four absorbs the conversion from a harmonic to a pointwise wire bound. -/
def FirstRate (ν : State) (o : Site) (s d : ℕ) (K : ℝ) : Prop :=
  4 * tau (move o (box s)) (move o (box d)) 1 ≤ K * leg ν d / leg ν s

def SecondRate (ν : State) (o : Site) (s d : ℕ) (K : ℝ) : Prop :=
  tau (move o (box s)) (move o (box d)) 2 ≤ K * (amplitude ν d / amplitude ν s)

theorem FirstRate.actual (w : FirstRate ν o s d K) (μ : State) (hd : s ≤ d) :
    4 * harmonic betaChi μ (move o (box d)) (move o (box s)) 1 ≤
      K * leg ν d / leg ν s := by
  rw [harmonic_tau μ (cube_inside o hd)]
  exact w

theorem SecondRate.actual (w : SecondRate ν o s d K) (μ : State) (hd : s ≤ d) :
    harmonic betaChi μ (move o (box d)) (move o (box s)) 2 ≤
      K * (amplitude ν d / amplitude ν s) := by
  rw [harmonic_tau μ (cube_inside o hd)]
  exact w

theorem FirstRate.small (w : FirstRate ν o s (wallRadius r N α h x) K)
    (t : Level ν α C N h r x) (u : TrialThreshold α C (4 * C * K) N h) (hk : 1 ≤ K)
    (hs : s ≤ trialRadius r N α h x) (μ : State) :
    harmonic betaChi μ (move o (box (wallRadius r N α h x))) (move o (box s)) 1 ≤ 1 / 16 := by
  have h₁ : K ≤ 4 * C * K :=
    le_mul_of_one_le_left (zero_le_one.trans hk) (by linarith only [t.growth.constant])
  have h₂ := Real.sqrt_le_sqrt (axial_antitone t.growth.free hs)
  have h₃ := leg_pos t.growth.free (wallRadius r N α h x)
  have hb := u.bound t (hk.trans h₁)
  have he := (w.actual μ (hs.trans t.radii.2.1.le)).trans (le_trans
    (div_le_div₀ (mul_nonneg (zero_le_one.trans (hk.trans h₁)) h₃.le)
      (mul_le_mul_of_nonneg_right h₁ h₃.le) (leg_pos t.growth.free _) h₂) hb)
  linarith only [he]

theorem FirstRate.wired (w : FirstRate ν o s (wallRadius r N α h x) K)
    (t : Level ν α C N h r x) (u : TrialThreshold α C (4 * C * K) N h) (hk : 1 ≤ K)
    (hs : s ≤ trialRadius r N α h x)
    (a : FreeReference ν μ (move o (box (wallRadius r N α h x)))) :
    Wired ν μ o s (wallRadius r N α h x) K := by
  have hd : s ≤ wallRadius r N α h x := hs.trans t.radii.2.1.le
  have ht := (w.small t u hk hs μ).trans (by norm_num : (1 : ℝ) / 16 ≤ 1 / 8)
  exact fun y i => (a.wire_le (cube_inside o hd) ht y i).trans (w.actual μ hd)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay
end
