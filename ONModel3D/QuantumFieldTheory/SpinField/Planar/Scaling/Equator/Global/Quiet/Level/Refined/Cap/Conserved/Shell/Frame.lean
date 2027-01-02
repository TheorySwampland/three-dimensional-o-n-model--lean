module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Flux.Dilation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Triple.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Spin.Frame
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Multiplicity.Frame
import all NonzeroQFT.AngularVolume

/-! Both the fixed shell and the single-centre chart commute with a spatial orthogonal motion. The field values are moved by their actual radial representation. -/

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


open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (rotationPointEquiv measurePreserving_rotationPointEquiv)

theorem volume (hB : B.transpose * B = 1) (f : Point 2 → ℝ) :
    (∫ z, f (B.mulVec z)) = ∫ z, f z :=
  (measurePreserving_rotationPointEquiv B hB).integral_comp
    (rotationPointEquiv B hB).toHomeomorph.measurableEmbedding f

theorem covector (hB : B.transpose * B = 1) (x : Point 2) (j : Fin 3) :
    (∑ i, fderiv ℝ (bell 4 0) (B.mulVec x) (axis i) * B i j) =
      fderiv ℝ (bell 4 0) x (axis j) := by
  let R := rotationPointEquiv B hB
  have he : bell 4 0 ∘ R = bell 4 0 := by
    funext x
    change bell 4 0 (B.mulVec x) = _
    simp only [bell,gate,sub_zero,radialCut,radius_mulVec hB]
  have hd : ContDiff ℝ ∞ (bell 4 0) := contDiff_const.sub (gate_smooth _ _)
  have ht := ((hd.differentiable (by simp) (R x)).hasFDerivAt.comp x R.hasFDerivAt)
  rw [he] at ht
  have hh : R (axis j) = ∑ i, B i j • axis i := by
    change B.mulVec (axis j) = _
    ext i
    simp [axis,Finset.sum_apply,Pi.single_apply]
  have hm : fderiv ℝ (bell 4 0) x (axis j) =
      fderiv ℝ (bell 4 0) (B.mulVec x) (R (axis j)) := by rw [ht.fderiv]; rfl
  rw [hm,hh,map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,mul_comm]

theorem reading (hB : B.transpose * B = 1) (l : Fin n → Fin 2)
    (hi : Function.Injective (Fin.cons x z)) (u : P₀) :
    Flux.read G₀ Δ d l (B.mulVec x) (B.mulVec ∘ z) (frame s hB u).val =
      Flux.read G₀ Δ d l x z u.val := by
  have hc := s.geometry.conformal
  have hb := s.geometry.bounded
  obtain ⟨r,hr,hd⟩ := Stress.Insertion.Radial.Mirror.has_scale hi
  have hm : magnify r (B.mulVec x,B.mulVec ∘ z) = B.mulVec ∘ magnify r (x,z) := by
    funext j
    simp only [magnify,Function.comp_apply,Matrix.mulVec_smul,Matrix.mulVec_sub]
  have hy : Function.Injective (Fin.cons (B.mulVec x) (B.mulVec ∘ z)) := by
    rw [← Fin.comp_cons]
    exact (frame_injective hB).comp hi
  have he : ∀ j, 1 < radius (magnify r (B.mulVec x,B.mulVec ∘ z) j) := by
    rw [hm]
    exact frame_good hB hd
  have hz : Good (inversion ∘ magnify r (x,z)) :=
    (external l (magnify_injective (p := (x,z)) hr (Fin.cons_injective_iff.mp hi).2) hd).good
  have hf := Flux.formula hc hb (frame s hB u).property.1 l
    (p := (B.mulVec x,B.mulVec ∘ z)) hy hr he
  dsimp only at hf
  rw [hf,Flux.formula hc hb u.property.1 l (p := (x,z)) hi hr hd,hm,
    show inversion ∘ B.mulVec ∘ magnify r (x,z) = B.mulVec ∘ inversion ∘ magnify r (x,z)
      from funext fun j => inv_spatial hB _,size_frame Δ hB,← spatial_state hc hB _ hz,
    Ward.Spin.frame_val,spatial_inner hc hB]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Shell
end
