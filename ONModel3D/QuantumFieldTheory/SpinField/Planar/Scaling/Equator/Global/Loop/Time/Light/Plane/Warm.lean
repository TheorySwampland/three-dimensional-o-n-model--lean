module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Embedded

/-! # One microscopic step before positive heat evolution -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Plane

open Filter MeasureTheory Complex Ultra
open scoped Topology
open StatisticalMechanics UniqueCFT.Entropy
open Equator.Plane.Bridge (Config)
open NonGaussian (betaChi)

variable {ν : ProbabilityMeasure Config} (hν : IsFreeBoundaryState betaChi ν)

def advance : Ultra.operators Wave.Layer :=
  layerPower (step hν) (step_norm hν) (fun _ => 1)

private theorem tick_succ_limit {s : ℝ} (hs : 0 < s) :
    Tendsto (fun r : ℝ => ((Energy.ticks r s + 1 : ℕ) : ℝ) * r⁻¹) atTop (𝓝 s) := by
  simpa only [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_zero] using
    (Energy.tick_limit hs).add tendsto_inv_atTop_zero

private theorem pad_succ_limit {s : ℝ} (hs : 0 < s) :
    Tendsto (fun r : ℝ => ((Energy.ticks r s + 1 : ℕ) : ℝ) * (Energy.pad r * 2)) atTop (𝓝 0) := by
  have htail : Tendsto (fun r : ℝ => Energy.pad r * 2) atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun r => by unfold Energy.pad; positivity) ?_ (Energy.pad_limit hs)
    filter_upwards [eventually_ge_atTop (1 / s)] with r hr
    have hk : 1 ≤ Energy.ticks r s :=
      Nat.le_floor (by simpa only [Nat.cast_one] using (div_le_iff₀ hs).mp hr)
    exact le_mul_of_one_le_left (mul_nonneg (by unfold Energy.pad; positivity) zero_le_two)
      (Nat.one_le_cast.mpr hk)
  simpa only [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_zero] using
    (Energy.pad_limit hs).add htail

variable {U : Ultrafilter ℕ} {V : Ultrafilter Index} {t : ℕ → ℝ}
  (hv : (V : Filter Index) ≤ mesh U) (ht : Tendsto t U atTop)

include hv ht in
/-- A single lattice step before a fixed positive heat time has zero effect
on the limiting evolution. -/
theorem clock_advance {s : ℝ} (hs : 0 < s) (x : Ultra.Space V Wave.Layer) :
    (clock hν t).evolution V ((s : ℂ) * I) (operator V (advance hν) x) =
      (clock hν t).evolution V ((s : ℂ) * I) x := by
  let A := transfer (step hν)
  let hp (p : Index) : (A p).IsPositive := transfer_positive _ p (step_positive hν)
  let hn (p : Index) : ‖A p‖ ≤ 1 := (transfer_norm _ p).trans (step_norm hν)
  let P := layerPower (step hν) (step_norm hν) (fun i => count t s i + 1)
  have hr := speed_limit hv ht
  have he : (clock hν t).evolution V ((s : ℂ) * I) = operator V P :=
    (clock hν t).evolution_power V (r := speed t) (e := fun p => Energy.pad (speed t p))
      (speed_pos t) (fun p => Energy.pad_pos (speed_pos t p))
      A hn (Energy.motion_step A hp hn (speed_pos t)) hs
      (m := fun p => Energy.ticks (speed t p) s + 1) ((tick_succ_limit hs).comp hr)
      ((pad_succ_limit hs).comp hr) (X := P) (fun _ => rfl)
  have hmul : operator V P =
      operator V (layerPower (step hν) (step_norm hν) (count t s)) * operator V (advance hν) := by
    refine operator_mul V (.of_forall fun p => ?_)
    change A p ^ (count t s p.1 + 1) = A p ^ count t s p.1 * A p ^ 1
    exact pow_add _ _ _
  calc
    _ = operator V P x := by rw [hmul, ← clock_power hν hv ht hs]; rfl
    _ = _ := by rw [← he]

/-- Closure under the once-advanced ambient readings suffices to contain the
whole physical vacuum sector in the embedded plane. -/
theorem physical_le_core_of_advance
    (hX : ∀ X ∈ readings V t, ∀ x : Ultra.Space U (family ν),
      operator V (advance hν) (operator V X (embed hν hv x)) ∈
        LinearMap.range (embed hν hv).toLinearMap) :
    physical hν hv ht ≤ core hν hv t := by
  refine physical_le_core_of_heat hν hv ht fun X hread x hx s hs => ?_
  obtain ⟨u, hu⟩ := (show x.val ∈ LinearMap.range (embed hν hv).toLinearMap from hx)
  change embed hν hv u = x.val at hu
  obtain ⟨v, hv'⟩ := hX X hread u
  change embed hν hv v = operator V (advance hν) (operator V X (embed hν hv u)) at hv'
  rw [← hu, ← clock_advance hν hv ht hs, ← hv', clock_embed hν hv ht hs]
  exact LinearMap.mem_range_self _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Plane
end
