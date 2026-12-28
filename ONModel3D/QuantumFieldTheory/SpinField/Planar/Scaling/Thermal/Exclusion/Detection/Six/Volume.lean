module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Six.Strict
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Six.Truncation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Bridge.Joint

/-! The six-pair estimate in any finite free volume containing the
annulus. The unobserved interior and exterior are unrestricted. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Six

open StatisticalMechanics Filter MeasureTheory Stress.Fixed.Gap
open Stress.Fixed.Construction.WallGate
open Arm (BondState window)
open Arm.Band (firstAt last Many Tail)
open scoped Classical

variable {σ C K δ : ℝ} {t u L : ℕ} {Ω : Finset Site}

theorem requests (ht : 1 ≤ t) (hu : u ≤ 4*t) (hL : 64 * (64*t) ≤ L)
    (hΩ : window u L ⊆ Ω) (hδ : 0 ≤ δ)
    (hc : Angle.UniformCross (window u L) (firstAt u (64*t) L) (last u L) δ) :
    Many (Report.freeLaw Ω) (window u L) (64*t) L (2*δ) := by
  refine Arm.Band.many (by omega) hL Finset.sdiff_subset ?_ hΩ hδ hc
  intro x hx
  obtain ⟨hx,hn⟩ := Finset.mem_sdiff.mp hx
  exact Finset.mem_sdiff.mpr ⟨hx,fun he => hn (Critical.mem_box_norm.mpr
    ((Critical.mem_box_norm.mp he).trans (Nat.cast_le.mpr (by omega : 4*u ≤ 64*t - 1))))⟩

theorem jointAll : JointAll := by
  filter_upwards [eventually_ge_atTop 1] with t ht u hu hu' L hL n hn δ hδ hc
  exact pairEstimate (requests ht hu' hL (Arm.Tail.inc_window hu (by omega : L ≤ n)) hδ hc)

theorem joint : Joint := jointAll.basic

/-- A single constant for all outer volumes, even without a
prescribed shape for the complement of the observed window. -/
theorem volume_rate (hp : Thin.PowerOne σ C K) (hσ : 0 < σ) (hC : 0 ≤ C) :
    ∃ U > (0:ℝ), ∀ᶠ t : ℕ in atTop, ∀ u L : ℕ, u ≤ 4*t → 64 * (64*t) ≤ L →
      ∀ Ω : Finset Site, window u L ⊆ Ω →
        (∑ ω : BondState (window u L) with BadSix (64*t) L ω,
          Arm.Band.weight (Report.freeLaw Ω) ω) ≤ U * ((t:ℝ)/L) ^ (σ*6) := by
  obtain ⟨P,hP,h⟩ := Arm.Tail.annulus_tail hσ hC hp
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  refine ⟨price σ C K P,price_pos ..,?_⟩
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 1] with t ht ht' u L hu hL Ω hΩ
  have htail : Tail (Report.freeLaw Ω) (window u L) (64*t) L P :=
    hN (64*t) (by omega) (4*u) L (by omega) (by omega) Ω hΩ
  exact many_rate hp hσ.le hC ht' hL (fun _ => requests ht' hu hL hΩ) htail hP.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Six
