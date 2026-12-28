module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Copy.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Copy.Scale

/-! # Wick word bounds for every multiplicity of the white answers -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Joint.Copy

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

variable {μ : Channel.State} {X : ℝ} {D : Finset White.Tag} {A L : Finset Tag}
    {m : Tag → ℝ} {B : Tag → Tag → ℝ} {n : ℕ}

open Signs

def mean (c : Copies X D 1) (e : Copies X D n) (m : Tag → ℝ) (j : Tag) : ℝ :=
  weight e j * m (project c e j)

def pair (c : Copies X D 1) (e : Copies X D n) (B : Tag → Tag → ℝ)
    (j k : Tag) : ℝ :=
  weight e j * weight e k * B (project c e j) (project c e k)

theorem pair_symm (c : Copies X D 1) (e : Copies X D n)
    (hB : ∀ i j, B i j = B j i) (i j : Tag) : pair c e B i j = pair c e B j i := by
  rw [pair,pair,hB,mul_comm (weight e i)]

theorem mean_old (c : Copies X D 1) {e : Copies X D n}
    (he : Disjoint A e.labels) (m : Tag → ℝ) {j : Tag} (hj : j ∈ A) :
    mean c e m j = m j := by rw [mean,weight_old he hj,project_old c he hj,one_mul]

theorem pair_old (c : Copies X D 1) {e : Copies X D n}
    (he : Disjoint A e.labels) (B : Tag → Tag → ℝ) {j k : Tag} (hj : j ∈ A) (hk : k ∈ A) :
    pair c e B j k = B j k := by
  rw [pair,weight_old he hj,weight_old he hk,project_old c he hj,project_old c he hk,
    one_mul,one_mul]

theorem word (c : Copies X D 1) (e : Copies X D n) (he : Disjoint L e.labels)
    (hw : WordBound μ (L ∪ c.labels) m B) :
    WordBound μ (L ∪ e.labels) (mean c e m) (pair c e B) := by
  intro ι _ S t k ht
  let w := fun i => weight e (t i)
  let p := fun i => project c e (t i)
  let f := fun σ => ∏ i ∈ S, leg (p i) (k i) σ
  have h := hw S p k (fun i hi => project_mem c he (ht i hi))
  have hp : 0 ≤ ∏ i ∈ S, w i := prod_nonneg fun i _ => weight_nonneg e (t i)
  have hprod (σ : Channel.Field) : (∏ i ∈ S, leg (t i) (k i) σ) = (∏ i ∈ S, w i) * f σ := by
    rw [show f σ = ∏ i ∈ S, leg (p i) (k i) σ by rfl,← prod_mul_distrib]
    exact prod_congr rfl fun _ _ => leg_project c e _ _ _
  simp_rw [hprod]
  rw [integral_const_mul,abs_mul,abs_of_nonneg hp]
  unfold mean pair
  rw [matching_scale]
  exact mul_le_mul_of_nonneg_left h hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Joint.Copy
end
