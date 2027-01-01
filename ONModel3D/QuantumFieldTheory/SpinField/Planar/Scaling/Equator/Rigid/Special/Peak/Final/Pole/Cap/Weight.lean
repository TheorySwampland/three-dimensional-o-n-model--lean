module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pole.Grid.Delta
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Contract.Sum
import Mathlib.Tactic.Ring

/-! Read a compact cap exactly as a weighted sum of translated, normalized spins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pole.Cap

open StatisticalMechanics Critical NonGaussian Real Set Filter MeasureTheory Stress.Fixed
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame cut_mem cut_one)
open QFTInfra.Foundation (Point radius)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : Frame}
    {s t E B C R d h : ℝ} {x y c : Point 2}

variable {i k : Site}

open Equator.Quiet.Sphere.Probe (mean)
open Equator.Quiet.Sphere.Probe.Box (weights axial axial_eq axial_limit)
open Stress.Fixed.Construction.Response (mesh mesh_val)
open Grid (loc coeff)
variable {Ω : Finset Site} {L : ℝ}


def weight (t : ℝ) (f : RealTest) (i : Site) :=
  (mesh (Equator.Quiet.Profile.width t)).val^3 * f (loc t i)

theorem weighted (hν : IsFreeBoundaryState betaChi ν) {S : LatticeFamily} (hS : IsRawField S)
    {q f : RealTest} (hq : Collision.Window q) (hf : Collision.Window f)
    (hΩ : ∀ i ∉ Ω, f (loc t i) = 0) :
    mean (actual ν S t) q f = ∑ i ∈ Ω, weight t f i *
      Grid.center ν t (Grid.shifted (coeff ν t q) i) := by
  let N := Equator.Quiet.Profile.width t
  let a := coeff ν t q
  have ha : Grid.Local a := Grid.compact hq.1 ν t
  simp only [Grid.center,← Grid.translation hν (Grid.compact hq.1 ν t)]
  apply tendsto_nhds_unique (axial_limit hν hS (fieldUnit ν t) (mesh N) hq hf)
  refine (tendsto_finsetSum Ω fun i _ =>
    ((Grid.limit hν ha i).div_const (amp ν t)).const_mul (weight t f i)).congr' ?_
  filter_upwards [eventually_ge_atTop Ω] with Λ hΛ
  let summand := fun i => weight t f i *
    (axial (Grid.restrict Λ a) (Grid.atSite Λ i) / amp ν t)
  have he : ∑ i ∈ Ω, summand i = ∑ i ∈ Λ, summand i :=
    Finset.sum_subset hΛ fun i _ hi => by simp only [summand,weight,hΩ _ hi,mul_zero,zero_mul]
  change (∑ i ∈ Ω, summand i) = axial _ _
  rw [he,← Finset.sum_coe_sort Λ summand,axial_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold summand weight a
  rw [Grid.single i.property,Grid.restrict_coeff]
  change _ = ((mesh N).val^3 * (amp ν t)⁻¹ * f (loc t i.val)) * _
  ring

theorem estimate (hν : IsFreeBoundaryState betaChi ν) {S : LatticeFamily}
    (hS : IsRawField S) {q f : RealTest} (hq : Collision.Window q) (hf : Collision.Window f)
    {z : ℝ} (h : ∀ i, f (loc t i) ≠ 0 →
      |Grid.center ν t (Grid.shifted (coeff ν t q) i) - z| ≤ C) :
    |mean (actual ν S t) q f - Contract.mass t f*z| ≤ Contract.mass t f*C := by
  obtain ⟨N,hN⟩ := OrderedPhase.exists_sample_box
    (inverseMesh (mesh (Equator.Quiet.Profile.width t))) f hf.1
  have hv : ∀ i ∉ box N, weight t f i = 0 := fun i hi => mul_eq_zero_of_right _ (hN i hi)
  have he : Contract.mass t f = ∑ i ∈ box N, weight t f i := tsum_eq_sum hv
  rw [weighted hν hS hq hf (Ω := box N) hN,he,Finset.sum_mul,Finset.sum_mul,← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => ?_)
  by_cases hi : f (loc t i) = 0
  · simp only [weight,hi,mul_zero,zero_mul,sub_zero,abs_zero,le_refl]
  have hp : 0 ≤ weight t f i := mul_nonneg (pow_pos (mesh _).property 3).le (hf.2 _)
  rw [← mul_sub,abs_mul,abs_of_nonneg hp]
  exact mul_le_mul_of_nonneg_left (h i hi) hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pole.Cap
end
