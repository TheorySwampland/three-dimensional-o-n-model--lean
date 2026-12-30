module

import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Horizon.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Horizon.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Transfer

/-! A finite combination of magnetic words has a bounded first
prediction and its limiting mirror is computed by the critical
matrix on the same words. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Horizon

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry Stress.Insertion.Radial
open Dose.Leg (Geometry Magnetic)
open NonGaussian.Pairing (WordBound)
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Q : FieldLaw 2} {μ : Crossing.Spectrum} {Δ h d : ℝ}

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open Stress.Fixed (Observable IsBoundedObservable)
open Detect (Row gibbsAverage prediction)
open QFTInfra.Lattice.MaximalCorrelation (axisReflection)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}

open Stress.Fixed.Shell (mirror)

namespace Scale

variable (m : Scale ν S hS p Q) (r : Bond.Radial Q Δ μ)
    {ι : Type} [Fintype ι] {w : ι → Word} {c : ι → ℝ}
    {x : ∀ j, ℕ → Fin (w j).length → Site}

def packet (w : ι → Word) (c : ι → ℝ) (x : ∀ j, ℕ → Fin (w j).length → Site)
    (i : ℕ) : Observable := fun σ => ∑ j, c j * m.sample r (w j) (x j) i σ

structure Localized (X : ℕ → Observable) : Prop where
  cont : ∀ i, Continuous (X i)
  controls : ∃ A : ℝ, 0 < A ∧ ∀ᶠ i in atTop,
    DependsOn (X i) (box (2*m.u i) : Set Site) ∧
    ∀ L : ℕ, 2*m.u i ≤ L → ∀ σ, |gibbsAverage (m.β i) (box (L-1)) (X i) σ| ≤ A

theorem localized (hx : ∀ j, m.Tracks (w j) (x j)) : m.Localized (m.packet r w c x) := by
  constructor
  · exact fun i => continuous_finsetSum _ fun j _ =>
      (m.continuous_sample r (w j) (x j) i).const_mul _
  choose A hA ha using fun j => m.sample_bounded r (hx j)
  have h₀ : 0 ≤ ∑ j, |c j| * A j :=
    Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (hA j).le
  refine ⟨(∑ j, |c j| * A j) + 1,by positivity,?_⟩
  filter_upwards [eventually_all.mpr ha] with i hi
  constructor
  · intro σ τ he
    unfold packet
    exact Finset.sum_congr rfl fun j _ => congrArg (c j * ·) ((hi j).1 he)
  intro L hL σ
  unfold packet
  rw [(gibbs_reader (m.β i) (L-1) σ).sum Finset.univ c (fun j => m.continuous_sample r _ (x j) i)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum ?_).trans
    (le_add_of_nonneg_right zero_le_one))
  intro j _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left ((hi j).2 L hL σ) (abs_nonneg _)

theorem packet_square (w : ι → Word) (c : ι → ℝ) (x : ∀ j, ℕ → Fin (w j).length → Site)
    (i H : ℕ) :
    (∫ σ, m.packet r w c x i σ * m.packet r w c x i (σ ∘ axisReflection 2 (2*H))
      ∂(m.law i).toMeasure) = ∑ j, ∑ k, c j * c k *
        ∫ σ, m.sample r (w j) (x j) i σ * m.sample r (w k) (x k) i (σ ∘ axisReflection 2 (2*H))
          ∂(m.law i).toMeasure := by
  let F j k := fun σ : SpinConfiguration 2 => m.sample r (w j) (x j) i σ *
    m.sample r (w k) (x k) i (σ ∘ axisReflection 2 (2*H))
  have hc (j k) : Continuous fun σ => c j * c k * F j k σ :=
    ((m.continuous_sample r _ (x j) i).mul ((m.continuous_sample r _ (x k) i).comp
      (continuous_pi fun _ => continuous_apply _))).const_mul _
  have he (σ) : m.packet r w c x i σ * m.packet r w c x i (σ ∘ axisReflection 2 (2*H)) =
      ∑ j, ∑ k, c j * c k * F j k σ := by
    simp only [packet,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _
  simp only [he]
  rw [integral_finsetSum _ fun j _ =>
    (IsBoundedObservable.of_continuous (continuous_finsetSum _ fun k _ => hc j k)).integrable _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ fun k _ => (IsBoundedObservable.of_continuous (hc j k)).integrable _]
  exact Finset.sum_congr rfl fun _ _ => integral_const_mul _ _

theorem mirror_limit {v H : ℕ → ℕ} (hv : StrictMono v) (hh : 2 ≤ h)
    (hH : Tendsto (fun i => (H i:ℝ)/m.u (v i)) atTop (𝓝 h))
    (hx : ∀ j, m.Tracks (w j) (x j)) :
    Tendsto (fun i => mirror (m.law (v i)) (m.packet r w c x (v i)) (H i))
      atTop (𝓝 (Real.sqrt (reflect r.K w c h))) := by
  have ht := tendsto_finsetSum Finset.univ fun j _ => tendsto_finsetSum Finset.univ fun k _ =>
    (m.entry_limit r hv hh hH (hx j) (hx k)).const_mul (c j * c k)
  exact ht.sqrt.congr fun i => congrArg Real.sqrt (m.packet_square r w c x (v i) (H i)).symm

end Scale

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Horizon
end
