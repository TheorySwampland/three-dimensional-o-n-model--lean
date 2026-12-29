module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Curl.Dyadic.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Primary.Sphere.Degree

/-! Homogeneity of degree three makes the radial contraction
constant along the renormalized dyadic shrink sequence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Sphere

open Critical Critical.Interaction Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Infrared.Moving (Chart)
open Stress.Multiple.Expansion.Window (Block)
open Stress.Shear.Net.Window (Exterior raw)
open Stress.Shear.Positive (outside)
open Stress.Insertion.Radial (size inv_twice vector state vector_eq_state)
open FirstZero.Ball (integrate integrate_limit_open)
open Collision.Split (bump bump_at)
open scoped Topology InnerProductSpace

open Curl.Dyadic (Interior half half_le shrink contract_shrink difference SummableErrors Predicts Measured)

variable {μ : FieldLaw 2} {K : Kernel 2} {Δ : ℝ} {A : ScalarEntries}

private theorem reads_contract (d : Local μ A) (h : Chart μ K Δ) (P : Interior μ)
    (hP : ∀ a : Block, Exterior a →
      ⟪P.val,raw h.regular.products a⟫_ℝ = integrate (fun y => (Real.sqrt 2)^a.n * A a.n a.l y 0) a.f) :
    Reads A (h.contract P) := by
  intro a
  have hx : a.outer ∈ exterior a.length := ⟨a.outer_distinct,a.outside⟩
  let f := fun j i => bump (a.outer i) j
  have hc : ContinuousOn (fun y => ⟪h.contract P,outside K Δ a.label y⟫_ℝ)
      (exterior a.length) :=
    continuousOn_const.inner (continuous_outside h _)
  have hL := integrate_limit_open (F := f) (open_exterior _) hc hx Rotation.radius_tendsto
    (fun j i => bump_at _ _)
  have hR := integrate_limit_open (F := f) (open_exterior _)
    ((continuousOn_const (c := (Real.sqrt 2)^a.length)).mul (d.continuous a.label))
    hx Rotation.radius_tendsto (fun j i => bump_at _ _)
  have he := tendsto_nhds_unique_of_eventuallyEq hL hR
    ((bump_exterior hx a.label).mono fun j hj => (measured h P hj).symm.trans (hP _ hj))
  have hinv : inversion ∘ a.outer = a.point := funext fun i => inv_twice (a.point i)
  have hword : outside K Δ a.label a.outer =
      a.scale Δ • vector (Stress.magneticExtension K) Δ a := by
    change size Δ (inversion ∘ a.outer) •
      state (Stress.magneticExtension K) Δ a.label (inversion ∘ a.outer) = _
    rw [hinv,vector_eq_state]
    rfl
  rw [hword,real_inner_smul_right] at he
  exact (eq_div_iff (a.scale_pos Δ).ne').mpr ((mul_comm _ _).trans he)

theorem Local.measured (d : Local μ A) (h : Chart μ K Δ) (hs : Scaled Δ A) :
    Measured h A := by
  obtain ⟨_,P,hP⟩ := d.observation
  have heig := (reads_contract d h P hP).degree h.conformal h.bounded hs
  let step (x : Interior μ) := (8:ℝ) • shrink h x
  let U (n : ℕ) := (step^[n]) P
  have hu (n : ℕ) : U (n+1) = (8:ℝ) • shrink h (U n) := by
    simp only [U,Function.iterate_succ_apply',step]
  have hc (n : ℕ) : h.contract (U n) = h.contract P := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [hu, map_smul, contract_shrink, ih,heig half.val ⟨half.property,half_le⟩,smul_smul]
      have hm : (8:ℝ) * half.val ^ (3:ℝ) = 1 := by norm_num [half,Real.rpow_ofNat]
      rw [hm,one_smul]
  refine ⟨d.continuous, U, ‖P‖,?_,?_,?_⟩
  · change Summable (fun n => (8:ℝ)^n * ‖difference h U n‖)
    apply (summable_nat_add_iff 1).mp
    simpa only [difference,hu,sub_self,norm_zero,mul_zero] using
      (summable_zero : Summable fun _ : ℕ => (0:ℝ))
  · intro n
    refine ⟨P.val,le_rfl,fun a => ?_⟩
    rw [h.cross (U n) a,h.cross P a,hc n]
  · intro a ha
    refine tendsto_const_nhds.congr fun n => ?_
    rw [Sphere.measured h (U n) ha,hc n,← Sphere.measured h P ha]
    exact (hP a ha).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Sphere
end
