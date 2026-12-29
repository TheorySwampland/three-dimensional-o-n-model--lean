module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Matching.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Kernel.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Assembly.Grid

/-! The unit-spin charge and its pair kernel converge with the same
cylinder leg mass. The factor two in the edge is the sum of the two
real spin components. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular

open Critical Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.Insertion.Radial
open Stress.Insertion.Radial.Buffer
open Thermal.Dose.Leg (Magnetic Geometry)
open Thermal.Dose.Neutral.Fourier (leg product cosine)
open scoped Topology InnerProductSpace ComplexConjugate

variable {K : Kernel 2} {Δ s : ℝ} {n m : ℕ}

open NonGaussian (betaChi twoPoint)
open NonGaussian.Dipole (corr)
open Thermal.Infrared.Replica.Matching (charge)
open Equator.Rigid (Measured normalizedKernel)
open Equator.Law (dimension)
open Wall.Read (gain)
open Stress.Shear.Net.Quadrature (tile position_tendsto)
variable {ν : Thermal.Bond.State} {S : LatticeFamily} {f : RealTest}
    {u : ℕ → ℕ} {Q : FieldLaw 2}

def factorAt (ν : Thermal.Bond.State) (S : LatticeFamily) (f : RealTest)
    (Q : FieldLaw 2) (a : Spacing) (z : Point 2) :=
  mass (dimension f Q) z * (gain Q * (probeUnit ν S f a).val)

private theorem coordinate_pair (hν : IsFreeBoundaryState betaChi ν) (x y : Site) :
    spinMoment ν ![0,0] ![x,y] = twoPoint ν (x-y) / 2 := by
  let h₀ := NonGaussian.Mesh.input_of_free hν
  simp only [spinMoment,Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one]
  rw [h₀.symmetric.coordinate_pair h₀.reflected.stationary,
    ← NonGaussian.Threshold.twoPoint_eq,← NonGaussian.Threshold.twoPoint_neg hν (y-x),neg_sub]
  norm_num

variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : f ≠ 0)
    (h : Realizes ν S f u Q)
include hν hS hf h

theorem spin_limit (z : Config 2 n) (hz : Function.Injective z) (l : Spin.Color n) :
    let a i := reciprocal (u i) (h.pos i)
    Tendsto (fun i => (gain Q * (probeUnit ν S f (a i)).val)^n *
      spinMoment ν l (tile (a i) ∘ z)) atTop (𝓝 (normalizedKernel Q n l z)) := by
  intro a
  have ha := vanishing_reciprocal h.strict h.pos
  have hh : Tendsto (fun i => position (a i) ∘ (tile (a i) ∘ z)) atTop (𝓝 z) :=
    tendsto_pi_nhds.mpr fun j => position_tendsto ha (z j)
  have ht := (Equator.Magnetic.tendsto hν hS hf ha h.limit.1 l hz hh).const_mul ((gain Q)^n)
  refine ht.congr fun i => ?_
  rw [mul_pow,mul_assoc]

theorem reading_limit (z : Config 2 n) (hz : Function.Injective z) (q : Fin n → Bool) :
    let a i := reciprocal (u i) (h.pos i)
    Tendsto (fun i => (∏ j, factorAt ν S f Q (a i) (z j)) *
      corr ν (charge q (tile (a i) ∘ z))) atTop
      (𝓝 (reading (normalizedKernel Q) (dimension f Q) q z)) := by
  intro a
  let w := ∏ j, mass (dimension f Q) (z j)
  have ht (l) := ((spin_limit hν hS hf h z hz l).const_mul w).const_mul (product q l).re
  simp only [reading,Buffer.cylinder,spin,magneticExtension_spin]
  refine (tendsto_finsetSum _ fun l _ => ht l).congr fun i => ?_
  change _ = _ * NonGaussian.Bridge.Arm.readCharge ν
    (Thermal.Heat.Sign.charge q (tile (a i) ∘ z))
  rw [Thermal.Heat.Sign.read_eq]
  simp only [factorAt,Finset.prod_mul_distrib,Fin.prod_const,Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← mul_pow]
  change _ = w * (gain Q * (probeUnit ν S f (a i)).val)^n *
    ((product q l).re * spinMoment ν l (tile (a i) ∘ z))
  ring

theorem edge_limit (hw : Measured ν S f) (hh : 0 < gain Q) (x y : Point 2) (hxy : x ≠ y) :
    let a i := reciprocal (u i) (h.pos i)
    Tendsto (fun i => factorAt ν S f Q (a i) x * factorAt ν S f Q (a i) y *
      twoPoint ν (tile (a i) x - tile (a i) y)) atTop (𝓝 (2 * edge (dimension f Q) x y)) := by
  intro a
  have hu := Equator.Rigid.normalized_twoPoint hν hS hf h.cluster
    (Wall.Read.Word.Kernel.positive hh) (hw.primary hν hS hf h.cluster).2.1 0 0 x y hxy
  have ht := (spin_limit hν hS hf h ![x,y] (Matrix.injective_pair_iff_ne.mpr hxy)
    ![0,0]).const_mul (2 * mass (dimension f Q) x * mass (dimension f Q) y)
  erw [hu,ite_eq_left rfl,interaction_radius,show 2 * mass (dimension f Q) x * mass (dimension f Q) y *
    radius (x-y)^(-2*dimension f Q) = 2 * edge (dimension f Q) x y by unfold edge; ring] at ht
  refine ht.congr fun i => ?_
  have he : tile (a i) ∘ ![x,y] = ![tile (a i) x,tile (a i) y] := by
    funext j
    fin_cases j <;> rfl
  erw [he,coordinate_pair hν (tile (a i) x) (tile (a i) y)]
  unfold factorAt
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Angular
end
