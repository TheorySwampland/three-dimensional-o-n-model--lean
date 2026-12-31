module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Reference.Arm.Mean
public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Flag.Continuous
import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Cost.Result
import Mathlib.Tactic

/-! On either reference graph, the local test sees only the image of
the box under the site map. Pointwise removal of small amplitudes
commutes with this restriction. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Reference.Arm

open Classical ShortArm.Flag
open LeeYang (mean)
open PhaseDiagram.Decay.Radial (rad)

variable {I : Type} [Fintype I] {N : ℕ+} {β : ℝ} {a : Fin N} {n r P : ℕ} {x : Site}
    {H : (I → Spin N) → ℝ}

theorem bound (hβ : 0 ≤ β) (hn : 3 ≤ n) (hC : 12 * β + 1 ≤ (n:ℝ)) (hr : r ≤ n^8)
    (hx : rad x + n ≤ r) (hH : Continuous H) (p : ↥(box r) → I)
    (hpair : ∀ y ∈ Wire.wall r, mean H (fun τ =>
      let σ : Pattern N (box r) := fun i => τ (p i)
      |axis a σ x| * |axis a σ y| * test β a (box r) (fun A => if conn A x y then 1 else 0) σ)
        ≤ 1 / (n:ℝ)^pairPower P) :
    mean H (fun τ => reach β a r x (fun i => τ (p i))) ≤ 1/(n:ℝ)^P := by
  let R (τ : I → Spin N) : Pattern N (box r) := fun i => τ (p i)
  let G (y : Site) (τ : I → Spin N) := |axis a (R τ) x| * |axis a (R τ) y| *
    test β a (box r) (fun A => if conn A x y then 1 else 0) (R τ)
  have hc : Continuous R := continuous_pi fun i => continuous_apply (p i)
  have hg (y : Site) : Continuous (G y) :=
    (((continuous_axis a (box r) x).abs.mul (continuous_axis a (box r) y).abs).mul
      (continuous_test β a (box r) (fun A => if conn A x y then 1 else 0))).comp hc
  have hd : 0 < cutoff n P := by
    have : 0 < n := by omega
    unfold cutoff
    positivity
  have hw : x ∉ Wire.wall r := by
    intro h
    have := (Finset.mem_filter.mp h).2
    omega
  exact mean_cutoff hβ hn hC hr hH ((continuous_reach β a r x).comp hc) G hg
    (fun τ => Cost.reach_le hβ hd hw a (R τ)) hpair

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Reference.Arm
