module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Kernel.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Deficit.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Tower.Square.Moment
import Mathlib.Tactic.Linarith

/-! The two-root harmonic approximation in the row's own free
state, with all fixed even moments of the square-root error. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Kernel

open MeasureTheory StatisticalMechanics PhaseDiagram LayerBridge.Surface
open Equator.Window.Ramp.Budget Equator.Window.Ramp.Budget.Trial
open Plan.Scale (leg)
open Relay

theorem approximation (ht : Current.BoundedTwist) (p : ℕ) (hp : Even p) (hp' : p ≠ 0) :
    ∃ (L : ℕ) (C : ℝ), 2 ≤ L ∧ 1 ≤ C ∧
      ∀ (b : Length.Band) (o : Site) (l d : ℕ), 1 ≤ l → L*l ≤ d →
        (8:ℝ)*d*m b ≤ 1 →
        let ν := XY.freeState b
        let D := move o (box d)
        let F := move o (box l)
        (∫ σ, error b ν D F (signal b ν D F) σ ^ p ∂ν.toMeasure) ≤
          (C * cost ν l d)^p := by
  have h₁ := Nat.one_le_iff_ne_zero.mpr hp'
  obtain ⟨A,hA,ha⟩ := Tower.square_moment ht p h₁
  obtain ⟨B,hB,hb⟩ := Tower.deficit_moment ht p h₁
  obtain ⟨L,C,hL,hC,h⟩ := moment ht p hp hp' (zero_le_one.trans hA) (zero_le_one.trans hB)
  refine ⟨L,C,hL,hC,?_⟩
  intro b o l d hl hld hm
  have hd := (Nat.le_mul_of_pos_left l (show 0 < L by omega)).trans hld
  exact h b o l d hl hld hm (ha b o l d hl hd) (hb b o l d hl hd hm)

theorem wires (ht : Current.BoundedTwist) :
    ∃ (L : ℕ) (K : ℝ), 2 ≤ L ∧ 1 ≤ K ∧
      ∀ (b : Length.Band) (o : Site) (l d : ℕ), 1 ≤ l → L*l ≤ d →
        (8:ℝ)*d*m b ≤ 1 →
        let ν := XY.freeState b
        let D := move o (box d)
        let F := move o (box l)
        (∀ y i, |wire b ν D F y i| ≤ K * leg ν d / leg ν l) ∧
        K * leg ν d / leg ν l ≤ 1/16 ∧ ∀ σ i, |signal b ν D F σ i| ≤ 1 := by
  obtain ⟨K,_,hK,_,h⟩ := Wired.rates ht
  obtain ⟨L,hL,hu⟩ := Probe.separated ht hK
  refine ⟨L,K,hL,hK,?_⟩
  intro b o l d hl hld hm ν D F
  have hd := (Nat.le_mul_of_pos_left l (show 0 < L by omega)).trans hld
  have hw : (d:ℝ)*m b ≤ 1 := by linarith only [hm]
  have hb := (Length.in_band b.property).1.le
  have hν := XY.freeState_free hb
  have hi := Angle.Invariant.full hν F
  have hF : F ⊆ D := cube_inside o hd
  have hh := inRegion_of_gibbs (free_isGibbs hν) D
  have hk := (h b o l d hl hd hw ν).1
  have he := hu b l d hl hld hw
  have hs : harmonic b ν D F 1 ≤ 1/8 := by
    have hh' : 4 * harmonic b ν D F 1 ≤ 1/16 := hk.trans he
    linarith only [hh']
  refine ⟨fun y i => ?_,he,Angle.signal_bound hb hi (hh F hF).window hF
    (Probe.positive ht b o l d hl hd hm)⟩
  exact (Angle.wire_harmonic hb hi (hh _ le_rfl) hF hs (Quarter.full hb hF hν) y i).trans hk

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Kernel
