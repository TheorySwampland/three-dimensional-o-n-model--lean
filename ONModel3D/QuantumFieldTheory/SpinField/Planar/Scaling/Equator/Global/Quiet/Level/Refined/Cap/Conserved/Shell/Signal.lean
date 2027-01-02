module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Shell.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Parts
import Mathlib.Tactic.Ring

/-! The fixed shell reading of one column is linear for every test point. Multiplication by any continuous scalar leaves an integrable function. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Shell

open Critical QFTInfra.Foundation QFTInfra.CFT MeasureTheory Filter
open Stress (Tensor magneticExtension radialCut)
open Stress.Geometry
open Stress.Insertion.Radial
open Stress.Insertion.Radial.Mirror (frame_injective frame_good size_frame)
open Stress.WardFlux (radialFactor gate gate_smooth)
open Stress.WardFlux.Single (bell Captures interior_bell)
open Selection.Letter.Packet.Field.Radial (System)
open Equator.Rigid (normalizedKernel)
open Ward.Spin (frame)
open StressTensor.Unitarity (Angular)
open scoped Topology ContDiff RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ d e : ℝ} {B : Tensor} {n : ℕ} {a b : Fin 3}
    {x y : Point 2} {z : Config 2 n}
local notation "G₀" => magneticExtension (normalizedKernel Q)
local notation "P₀" => Primary (magneticExtension (normalizedKernel Q)) Δ d
local notation "T₀" => Triple.Space (Primary (magneticExtension (normalizedKernel Q)) Δ d)
variable (s : System Q Δ)


open Stress.Fixed.Construction.Response (integrable_weight)

def gradient (i : Fin 3) (x : Point 2) : ℝ := fderiv ℝ (bell 4 0) x (axis i)

def signal (l : Fin n → Fin 2) (z : Config 2 n) (x : Point 2) :
    T₀ →ₗ[ℝ] ℝ where
  toFun v := ∑ a, Flux.read G₀ Δ d l x z (v a).val * gradient a x
  map_add' u v := by
    simp only [PiLp.add_apply,Submodule.coe_add,map_add,add_mul,Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [PiLp.smul_apply,Submodule.coe_smul,map_smul,smul_eq_mul,RingHom.id_apply,
      Finset.mul_sum,mul_assoc]

theorem signal_apply (l : Fin n → Fin 2) (z : Config 2 n) (x : Point 2) (v : T₀) :
    signal l z x v = ∑ a, Flux.read G₀ Δ d l x z (v a).val * gradient a x := rfl

include s in
theorem integrable (l : Fin n → Fin 2) (hz : Function.Injective z)
    {i : Fin n} (hg : Captures (bell 4 0) z i)
    (v : T₀) {u : Point 2 → ℝ} (hu : Continuous u) :
    Integrable (fun x => u x * signal l z x v) := by
  have he : (fun x => u x * signal l z x v) =
      fun x => ∑ a, Flux.read G₀ Δ d l x z (v a).val * (u x * gradient a x) := by
    funext x
    rw [signal_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => mul_left_comm _ _ _
  rw [he]
  refine integrable_finsetSum _ fun a _ => integrable_weight
    (hu.mul ((hg.smooth.continuous_fderiv (by simp)).clm_apply continuous_const))
    ((hg.compact.fderiv_apply ℝ (axis a)).mul_left) ?_
  intro x hx
  have ht := tsupport_mul_subset_right (f := u) (g := gradient a) hx
  have hi := hg.gradient hz x (Stress.WardFlux.Single.Fields.evaluation_support (axis a) ht)
  exact (Flux.smooth s.geometry.conformal s.geometry.bounded (v a).property.1 l
    (p := (x,z)) hi).continuousAt.comp (f := fun y => (y,z))
      (continuousAt_id.prodMk continuousAt_const)

theorem rotated (hB : B.transpose * B = 1) (l : Fin n → Fin 2)
    (hz : Function.Injective z) {i : Fin n} (hg : Captures (bell 4 0) z i)
    (v : T₀) (x : Point 2) :
    signal l (B.mulVec ∘ z) (B.mulVec x) (Triple.carry B (frame s hB) v) =
      signal l z x v := by
  rw [signal_apply,signal_apply]
  by_cases ht : x ∈ tsupport (fderiv ℝ (bell 4 0))
  · have hi := hg.gradient hz x ht
    simp only [Triple.carry_apply,Submodule.coe_sum,Submodule.coe_smul,map_sum,map_smul,
      smul_eq_mul,reading s hB l hi,Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold gradient
    rw [← covector hB,Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  have hh : ∀ a, gradient a x = 0 := fun a => by
    rw [gradient,image_eq_zero_of_notMem_tsupport ht]; rfl
  have hu : ∀ a, gradient a (B.mulVec x) = 0 := by
    intro a
    have h := covector (Ward.Spin.transpose hB) (B.mulVec x) a
    rw [Matrix.mulVec_mulVec,hB,Matrix.one_mulVec] at h
    rw [gradient,← h]
    exact Finset.sum_eq_zero fun i _ => mul_eq_zero_of_left (hh i) _
  simp [hu,hh]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Shell
end
