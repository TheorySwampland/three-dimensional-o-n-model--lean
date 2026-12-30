module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Substitute.Gram

/-! Two lists of magnetic sites have the same normalized correlation
on the critical and heated sequences when every limiting position
in the combined list is distinct. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Substitute

open Critical Filter MeasureTheory NonGaussian
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress Stress.Fixed
open Dose
open Dose.Scalar (Test meter remove reference)
open Heated.Insertion (Base)
open scoped Topology

variable {ν μ : Collision.State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}
    {F : Observable} {r n j k : ℕ} {A C ε : ℝ}


open Stress.Fixed.Shell (mirror)
open Heated.Insertion (centered centered_continuous centered_depends)
open Truncate (Strong high high_pow high_nonneg)
open Detect (Row)

variable {G : Observable} {R s : ℕ} {β a B : ℝ}


open QFTInfra.Foundation
open QFTInfra.Lattice.MaximalCorrelation (axisReflection)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open Heat (cosine)
open Heated.Exterior (gridWord)
open Heated.Insertion (mark far)
open Tangent (edgePair bondWord)


variable {Q : FieldLaw 2} {m : Horizon.Scale ν S hS p Q}
    {d : ℕ} {x : ℕ → Fin d → Site} {X : Config 2 d}

def weight (m : Horizon.Scale ν S hS p Q) (i : ℕ) :=
  (probeUnit ν S p (reciprocal (m.u i) (m.pos i))).val

theorem common (hi : Function.Injective X)
    (hx : Tendsto (fun i => m.atSite i ∘ x i) atTop (𝓝 X)) (l : Fin d → Fin 2) :
    ∃ c, Tendsto (fun i => weight m i ^ d * spinMoment ν l (x i)) atTop (𝓝 c) ∧
      Tendsto (fun i => weight m i ^ d * spinMoment (m.law i) l (x i)) atTop (𝓝 c) := by
  obtain ⟨Δ,e,⟨_,μ,⟨r⟩,_⟩,_⟩ := m.base.recovers.joint m.base.free m.base.nonzero m.mesh.1 m.mesh.2
  have h₁ := Dose.Sphere.point r m.base.free hS m.base.nonzero
    (vanishing_reciprocal m.mesh.1 m.pos) m.mesh.2.1 l hi hx
  have h₂ := Tangent.ambient_spin m.base m.mesh r m.heat m.small hi hx l
  have hU := (pow_pos r.unit.property d).ne'
  refine ⟨r.K d l X / (r.unit.val^d),((h₁.div_const _).congr fun i => ?_),
    ((h₂.div_const _).congr fun i => ?_)⟩ <;>
    simp only [weight,Dose.Sphere.unit,mul_pow,Horizon.Scale.law] <;> field_simp

variable {x y : ℕ → Fin (1+1) → Site} {X Y : Config 2 (1+1)}

theorem phase_sum (x : Fin (1+1) → Site) (σ : SpinConfiguration 2) :
    phase x σ = ∑ l : Fin 2, ∏ i : Fin (1+1), (σ (x i)).val l := by
  rw [phase_eq]
  have he := (Heat.Kernel.realPair_eq (x 0,x 1) σ).symm.trans (Heat.Kernel.dot _ σ)
  refine he.trans (Finset.sum_congr rfl fun l _ => ?_)
  rw [Fin.prod_univ_two]

theorem single (μ : Collision.State) (x : Fin (1+1) → Site) :
    (∫ σ, phase x σ ∂μ.toMeasure) =
      ∑ l : Fin 2, spinMoment μ (fun _ => l) x := by
  simp only [phase_sum,spinMoment]
  exact integral_finsetSum _ fun l _ => (IsBoundedObservable.of_continuous
    (continuous_spinProduct (N := 2) (fun _ => l) x)).integrable _

theorem joint (μ : Collision.State) (x y : Fin (1+1) → Site) :
    (∫ σ, phase x σ * phase y σ ∂μ.toMeasure) =
      ∑ l : Fin 2, ∑ j : Fin 2,
        spinMoment μ (Fin.append (fun _ => l) (fun _ => j)) (Fin.append x y) := by
  let F := fun (l j : Fin 2) (σ : SpinConfiguration 2) =>
    (∏ i, (σ (x i)).val l) * ∏ i, (σ (y i)).val j
  have hc (l j : Fin 2) : Continuous (F l j) :=
    (continuous_spinProduct (N := 2) (fun _ => l) x).mul (continuous_spinProduct (N := 2) (fun _ => j) y)
  have he (σ) : phase x σ * phase y σ = ∑ l, ∑ j, F l j σ := by
    simp only [phase_sum,Finset.sum_mul,Finset.mul_sum,F]
    rw [Finset.sum_comm]
  simp only [he]
  erw [integral_finsetSum _ fun l _ => (IsBoundedObservable.of_continuous
    (continuous_finsetSum _ fun j _ => hc l j)).integrable _]
  refine Finset.sum_congr rfl fun l _ => ?_
  erw [integral_finsetSum _ fun j _ => (IsBoundedObservable.of_continuous (hc l j)).integrable _]
  refine Finset.sum_congr rfl fun j _ => integral_congr_ae (.of_forall fun σ => ?_)
  simp only [F,Fin.prod_univ_add,Fin.append_left,Fin.append_right,Fintype.prod_unique]
  rfl

theorem phase_common (hi : Function.Injective X)
    (hx : Tendsto (fun i => m.atSite i ∘ x i) atTop (𝓝 X)) :
    ∃ c, Tendsto (fun i => weight m i ^ 2 * ∫ σ, phase (x i) σ ∂ν.toMeasure) atTop (𝓝 c) ∧
      Tendsto (fun i => weight m i ^ 2 * ∫ σ, phase (x i) σ ∂(m.law i).toMeasure) atTop (𝓝 c) := by
  choose c hc h using fun l : Fin 2 => common hi hx (fun _ => l)
  exact ⟨∑ l, c l,(tendsto_finsetSum Finset.univ fun l _ => hc l).congr fun _ => by
    rw [single,Finset.mul_sum],
    (tendsto_finsetSum Finset.univ fun l _ => h l).congr fun _ => by rw [single,Finset.mul_sum]⟩

theorem covariance_change (hi : Function.Injective (Fin.append X Y))
    (hx : Tendsto (fun i => m.atSite i ∘ x i) atTop (𝓝 X))
    (hy : Tendsto (fun i => m.atSite i ∘ y i) atTop (𝓝 Y)) :
    Tendsto (fun i => (weight m i ^ 2)^2 *
      (covariance (m.law i) (x i) (y i) - covariance ν (x i) (y i))) atTop (𝓝 0) := by
  have hxy : Tendsto (fun i => m.atSite i ∘ Fin.append (x i) (y i)) atTop
      (𝓝 (Fin.append X Y)) := by
    refine tendsto_pi_nhds.mpr fun j => ?_
    cases j using Fin.addCases with
    | left j => simpa only [Function.comp_apply,Fin.append_left] using! tendsto_pi_nhds.mp hx j
    | right j => simpa only [Function.comp_apply,Fin.append_right] using! tendsto_pi_nhds.mp hy j
  choose c hc h using fun l j : Fin 2 => common hi hxy (Fin.append (fun _ => l) (fun _ => j))
  obtain ⟨d,hd,hd'⟩ := phase_common (Fin.append_injective_iff.mp hi).1 hx
  obtain ⟨e,he,he'⟩ := phase_common (Fin.append_injective_iff.mp hi).2.1 hy
  have ht := ((tendsto_finsetSum Finset.univ fun l _ =>
    tendsto_finsetSum Finset.univ fun j _ => h l j).sub (hd'.mul he')).sub
    ((tendsto_finsetSum Finset.univ fun l _ =>
      tendsto_finsetSum Finset.univ fun j _ => hc l j).sub (hd.mul he))
  rw [sub_self] at ht
  refine ht.congr fun i => ?_
  simp only [covariance,joint,← Finset.mul_sum]
  ring!

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Substitute
end
