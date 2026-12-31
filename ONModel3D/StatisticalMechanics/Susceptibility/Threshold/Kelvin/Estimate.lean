module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Kelvin.Sum

/-! Error estimate for replacing a real magnetic leg by a finite
positive average. The coefficient of the point term is kept exact. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Kelvin

open QuantumFieldTheory.SpinField Critical Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open Planar.Stress Planar.Stress.Geometry
open Planar.Stress.Shear.Net.Window (Atom)
open scoped Topology
open Planar.Scaling Planar.Scaling.Thermal
open NonGaussian (betaChi)
open NonGaussian.Threshold (axial)
open Uniqueness (Realizes)
open Uniqueness.Rank.Radial.Wall.Read (gain observation)
open Equator.Rigid.Special (primaryLaws)
open Equator.Law (dimension)
open Planar.Recovery.Layer.Match.Sphere (unit)

variable {ν : Bond.State} {S : LatticeFamily} {f : RealTest} {u s : ℕ → ℕ}
    {Q : FieldLaw 2} {z : Point 2} {r : ℝ}

open Bond.Single.Germ (sites mem_sites)

private theorem average {E : Type} [AddCommGroup E] [Module ℝ E]
    (L : E →ₗ[ℝ] ℝ) {ι : Type} (I : Finset ι) (w : ι → ℝ) (X : ι → E) (Y : E)
    (A c : ℝ) {t B : ℝ} (hw : ∀ i, 0 ≤ w i) (hb : |L Y| ≤ B)
    (hX : ∀ i ∈ I, |L (X i) - L Y| ≤ t) :
    |L (A • ∑ i ∈ I, w i • X i) - c * L Y| ≤
      |A * ∑ i ∈ I, w i| * t + |A * (∑ i ∈ I, w i) - c| * B := by
  let M := ∑ i ∈ I, w i
  have hM : 0 ≤ M := Finset.sum_nonneg fun i _ => hw i
  have h₁ : |(∑ i ∈ I, w i * L (X i)) - M * L Y| ≤ M*t := by
    rw [show M = ∑ i ∈ I, w i from rfl,Finset.sum_mul,Finset.sum_mul,← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [← mul_sub,abs_mul,abs_of_nonneg (hw i)]
    exact mul_le_mul_of_nonneg_left (hX i hi) (hw i)
  simp only [map_smul,map_sum,smul_eq_mul]
  rw [show A * (∑ i ∈ I, w i * L (X i)) - c * L Y =
      A * ((∑ i ∈ I, w i * L (X i)) - M * L Y) + (A*M-c)*L Y by ring]
  refine (abs_add_le ..).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_mul,abs_of_nonneg hM,mul_assoc]
    exact mul_le_mul_of_nonneg_left h₁ (abs_nonneg _)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)

theorem estimate (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (f : RealTest) (Q : FieldLaw 2) (Δ : ℝ) (hz : radius z = 1/2)
    (hr : r < 1/16) (b : Bump z r) {n m : ℕ} (hn : 0 < n) (hu : n = 2*m)
    {v : Site} (hv : position (reciprocal n hn) v = z)
    (L : Bond.Observable →ₗ[ℝ] ℝ) {C B t : ℝ} (ht : t ≤ 1/2048)
    (hs : ∀ x ∈ tsupport ⇑(transform Δ b.g), dist x z < t)
    (hl : ∀ w, ‖w-v‖ ≤ (m:ℝ)/1024 →
      |L (Pairing.leg ν m w 0) - L (Pairing.leg ν m v 0)| ≤ C * (‖w-v‖ / (m:ℝ)))
    (hb : |L (Pairing.leg ν m v 0)| ≤ B) :
    let a := reciprocal n hn
    let W := factor ν S f Q a m * gridMass a (transform Δ b.g)
    |L (observation ν hS f Q Δ unit (atom b hz hr) hn) -
      normal Δ * L (Pairing.leg ν m v 0)| ≤ |W| * (|C| * (2*t)) + |W-normal Δ| * B := by
  intro a W
  have hw := b.window hz hr Δ
  rw [observation_eq hν hS f Q Δ hz hr b hn m]
  unfold W
  rw [← price_sum hw]
  refine average L (sites a _ hw) (price a (transform Δ b.g)) (fun w => Pairing.leg ν m w 0)
    (Pairing.leg ν m v 0) _ _ (price_nonneg hw a) hb ?_
  intro w hw'
  have hw₀ : transform Δ b.g (position a w) ≠ 0 := (mem_sites hw w).mp hw'
  have hd : ‖w-v‖ / (m:ℝ) ≤ 2*t := by
    rw [distance hn hu hv]
    exact mul_le_mul_of_nonneg_left (hs _ (subset_tsupport _ hw₀)).le zero_le_two
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr (by omega)
  have ha : ‖w-v‖ ≤ (m:ℝ)/1024 := by
    have h₁ : ‖w-v‖ / (m:ℝ) ≤ 1/1024 := by linarith only [hd,ht]
    linarith only [(div_le_iff₀ hm).mp h₁]
  exact (hl w ha).trans (mul_le_mul (le_abs_self _) hd (by positivity) (abs_nonneg _))

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Kelvin
end
