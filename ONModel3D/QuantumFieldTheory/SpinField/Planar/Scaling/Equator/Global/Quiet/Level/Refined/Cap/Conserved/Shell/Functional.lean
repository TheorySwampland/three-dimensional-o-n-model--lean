module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Shell.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Grade.Rotation
import Mathlib.Tactic.Ring

/-! Testing on the whole fixed shell gives a linear functional on the polarization space. The same volume and angular motion enter every slot. -/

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


variable {s}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : Test s d E) (m : Fin 2)

def functional (l : Fin n → Fin 2) (hz : Good z) : Module.Dual ℝ E where
  toFun u := radialFactor Δ z *
    ∫ x, signal (Fin.cons m l) (Flux.exterior z) x (T.value x u)
  map_add' u v := by
    simp only [map_add,integral_add (T.cost m l hz u) (T.cost m l hz v),mul_add]
  map_smul' c u := by
    simp only [map_smul,RingHom.id_apply,smul_eq_mul,integral_const_mul]
    ring

theorem apply_functional (l : Fin n → Fin 2) (hz : Good z) (u : E) :
    functional T m l hz u = radialFactor Δ z *
      ∫ x, signal (Fin.cons m l) (Flux.exterior z) x (T.value x u) := rfl

theorem exterior_frame (hB : B.transpose * B = 1) (z : Config 2 n) :
    Flux.exterior (B.mulVec ∘ z) = B.mulVec ∘ Flux.exterior z := by
  funext i
  cases i using Fin.cases with
  | zero => simp [Flux.exterior]
  | succ i => exact inv_spatial hB _

theorem covariance (hB : B.transpose * B = 1) (l : Fin n → Fin 2)
    (hz : Good z) (u : E) :
    functional T m l (hz.spatial hB) (T.motion.move B hB u) = functional T m l hz u := by
  have he : radialFactor Δ (B.mulVec ∘ z) = radialFactor Δ z :=
    congrArg Inv.inv (size_frame Δ hB z)
  rw [apply_functional,apply_functional,he,exterior_frame hB,← volume hB]
  refine congrArg (_ * ·) (integral_congr_ae (.of_forall fun x => ?_))
  rw [T.move,base_move s,rotated s hB _ (Flux.exterior_inj hz) (interior_bell hz)]

def Represents (u : E) (w : Space G₀ Δ) : Prop :=
  ∀ ⦃n : ℕ⦄ (l : Fin n → Fin 2) {z : Config 2 n} (hz : Good z),
    ⟪w,state G₀ Δ l z⟫ = functional T m l hz u

variable {T m} {u v : E} {w w' : Space (magneticExtension (normalizedKernel Q)) Δ}

theorem Represents.unique (h : Represents T m u w) (h' : Represents T m u w') : w = w' := by
  apply inner_vector_ext
  intro a
  rw [vector_eq_state,h _ a.good,h' _ a.good]

theorem Represents.frame (h : Represents T m u w) (hB : B.transpose * B = 1) :
    Represents T m (T.motion.move B hB u) (spatial G₀ Δ B w) := by
  intro n l z hz
  have ht := hz.spatial (Ward.Spin.transpose hB)
  have he := covariance T m hB l ht u
  have hu : B.mulVec ∘ B.transpose.mulVec ∘ z = z := by
    funext i
    rw [Function.comp_apply,Function.comp_apply,Matrix.mulVec_mulVec,
      mul_eq_one_comm.mp hB,Matrix.one_mulVec]
  rw [Thermal.Infrared.Energy.spatial_adjoint s.geometry.conformal hB,
    spatial_state s.geometry.conformal (Ward.Spin.transpose hB) _ hz,h _ ht]
  exact he.symm.trans (by simp only [apply_functional,hu])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Shell
end
