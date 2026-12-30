module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Source.Prepare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Source.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Result
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The local comparison needed on a centered cap. Both sources,
including the truncated source, are read in the original physical
representation. Dilation is used only to cost the preparation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong

open Critical Critical.Interaction Filter MeasureTheory NonGaussian
open Equator.Loop.Time
open Light.Plane (nested_le)
open Planar.Recovery.Plane (Realization future space)
open Planar.Recovery.Plane.Embedding (j)
open UniqueCFT.Entropy.Pulse (planeNet planeNet_monotone)
open UniqueCFT.Entropy.Sector (Rays)
open UniqueCFT.Modular.Inclusion (Ground Kinematics)
open UniqueCFT.Modular.Sector (DiskLaw)
open scoped Topology

def NearCaps {Q : FieldLaw 2} {Δ c : ℝ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ)
    (G : Ground H) (J : space Q →ₗᵢ[ℂ] H) : Prop :=
  ∀ τ : ℝ, τ < 1 → ∀ k : ℕ, ∀ᶠ T : ℝ in atTop,
    let m := T^(1/(3-Δ))
    ∀ r : ℝ, m^(-τ) ≤ r → r ≤ 1 →
    ∀ X Y : Lp ℝ 2 Q.toMeasure,
    ∀ (hx : MemLp (fun w => Real.exp (X w)) 2 Q.toMeasure)
      (hy : MemLp (fun w => Real.exp (Y w)) 2 Q.toMeasure),
    DensityReads hu (future.indicator (fun x => T * Sphere.weight (3-Δ) x)) X →
    DensityReads hu (future.indicator (capField Δ T r)) Y →
    Read.Align.Close (planeNet G.net (Metric.ball 0 r))
      (J (fieldSource hx)) (J (fieldSource hy)) (1/(m*r)^k)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter (ℕ × ℕ)}
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {Q : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {p : RealTest} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure Q π G (fun n => Planar.Recovery.Strong.Mesh.field S (probeUnit ν S p) (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S (probeUnit ν S p) (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hu : (U : Filter ℕ) ≤ atTop) (hv : (V : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)

local notation "j₀" => j r hν hS ha hl hn hu (nested_le U hv) ht he
local notation "P₀" => Planar.Recovery.Plane.Physical.ground hν hS ha hl hn hu hv ht he

theorem caps_grid (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) {Δ : ℝ} (hd : Scales Q Δ)
    (hc : Conformal (Magnetic.kernel Q) Δ) (K : Kinematics P₀)
    (hD : DiskLaw P₀) (hY : Rays P₀) (hC : Corner.Circles P₀)
    (hs : NearCaps (Sphere.calibrate hν hS hp hQ hd).2.1 P₀ j₀) :
    Caps P₀ (Sphere.vector r hν hS hp ha hl hd hu (nested_le U hv) ht he)
      (Sphere.freeEnergy hν hS hp hQ hd) Δ := by
  have hΔ := prepare_dimension hν hS hp hQ hd
  have h := Sphere.calibrate hν hS hp hQ hd
  have hf := (Rigid.Special.Interior.system hν hS hp hQ hd hc).covariance
  have hw : Disk.Covers hd hf (Planar.Recovery.Plane.common hν hS ha hl hn) P₀ j₀ :=
    (Disk.physical_reflections r hν hS ha hl hn hu hv ht he hp hd hf K hD hY hC).covers
  have hδ : 0 < 3-Δ := by linarith only [hΔ.2]
  have hm := tendsto_rpow_atTop (one_div_pos.mpr hδ)
  have hcost := diskCost_pos Δ 1
  refine ⟨diskCost Δ 1 * 5000^4,by positivity,fun τ hτ k => ?_⟩
  filter_upwards [hs τ hτ k,eventually_ge_atTop 1,hm.eventually_ge_atTop 1] with T hl' hT hm'
  intro m R hR hR'
  have hpT := zero_lt_one.trans_le hT
  have hm₁ : 1 ≤ m := hm'
  have hpm := zero_lt_one.trans_le hm₁
  have hr := (Real.rpow_pos_of_pos hpm _).trans_le hR
  have ha' : 1 ≤ m*R := by
    have hh := Real.one_le_rpow hm₁ (sub_nonneg.mpr hτ.le)
    rw [sub_eq_add_neg,Real.rpow_add hpm,Real.rpow_one] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left hR hpm.le)
  have hA : 1 ≤ T * R^(3-Δ) := by
    have hi : m ^ (3-Δ) = T := by
      unfold m
      rw [← Real.rpow_mul hpT.le,one_div,inv_mul_cancel₀ hδ.ne',Real.rpow_one]
    have hh := Real.one_le_rpow ha' hδ.le
    rwa [Real.mul_rpow hpm.le hr.le,hi] at hh
  have hF := Upper.spherical (3-Δ) hpT.le
  have hX := spherical_reads h.2.1 h.1 hpT.le
  have hx := hX.exp_mem hΔ h.2.2 hF hpT
  have hF' := capField_upper hpT.le Δ R
  obtain ⟨Y,hY'⟩ := hF'.reads h.2.1 h.1
  have hy := hY'.exp_mem hΔ h.2.2 hF' hpT
  have hg := physical_disk r hν hS ha hl hn hu hv ht he hp hQ K hw hΔ h.2.2 hF hT hX hx zero_lt_one
  have hu' := cap_prepare r hν hS ha hl hn hu hv ht he hp hQ K hD hY
    hw hc hΔ h.2.2 hr hpT hA hY' hy
  have hp' := hY'.one_le hν hS ha hl hn hΔ h.2.2 hF' hy
  have hn' := ((j₀).norm_map _).trans (fieldSource_norm hy (zero_lt_one.trans_le hp'))
  have hi := hl' R hR hR' _ _ hx hy hX hY'
  rw [spherical_source hν hS ha hl hn h.2.1 h.2.2 h.1 hx] at hg hi
  rw [mul_pow,← mul_assoc] at hu'
  refine ⟨hg.mono (planeNet_monotone (P₀).net (Metric.ball_subset_ball hR')) ?_,
    j₀ (fieldSource hy),hn',hu',hi⟩
  exact mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right hcost.le (by norm_num)) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong
end
