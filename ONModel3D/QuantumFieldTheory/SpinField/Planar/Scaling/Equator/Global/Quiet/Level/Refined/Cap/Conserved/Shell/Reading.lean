module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Shell.Coefficient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Shell.Functional

/-! Contract the free index of the physical Ward current before integration. This identifies the polarization representation with the actual contour vector. -/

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


open Stress.Visible.Spin (Family)
open Stress.WardFlux.Single (localCharge current)
variable {s}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : Test s d E} {m : Fin 2} {u : E}
    {w : Space (magneticExtension (normalizedKernel Q)) Δ}
    {V : Family (Primary (magneticExtension (normalizedKernel Q)) Δ d)}
    {U : Point 2 → Point 2}

def Contract (T : Test s d E) (V : Family P₀) (U : Point 2 → Point 2) (u : E) : Prop :=
  ∀ (x : Point 2) (i : Fin 3), T.value x u i = ∑ j, U x j • V i j

theorem Contract.integrand (h : Contract T V U u)
    (l : Fin n → Fin 2) (z : Config 2 n) (x : Point 2) :
    (∑ i, current (Flux.kernel G₀ Δ d (fun i j => (V i j).val)) l z U i x *
      fderiv ℝ (bell 4 0) x (axis i)) = signal l z x (T.value x u) := by
  rw [signal_apply]
  refine Finset.sum_congr rfl fun i _ => congrArg (· * gradient i x) ?_
  rw [h x i,Submodule.coe_sum,map_sum,current]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Flux.kernel_entry,Submodule.coe_smul,map_smul,smul_eq_mul,mul_comm]

theorem Contract.represents (h : Contract T V U u)
    (ha : Flux.Acts G₀ Δ d (fun i j => (V i j).val) m U w) : Represents T m u w := by
  intro n l z hz
  rw [ha _ hz,apply_functional,localCharge]
  exact congrArg (_ * ·) (integral_congr_ae (.of_forall fun x => h.integrand _ _ x))


theorem contract_force (s : System Q Δ) (q : ℝ) (v : P₀) (p : Point 2) :
    Contract (constant s d) (panel (base s d).angle q v) (fun _ => p)
      (force (base s d).angle q v p) :=
  fun _ i => force_apply (base s d).angle p i

theorem contract_torque (s : System Q Δ) (q : ℝ) (v : P₀) (R : Tensor) :
    Contract (linear s d) (panel (base s d).angle q v) (Flux.velocity R 0)
      (torque (base s d).angle q v R) := by
  intro x i
  simp only [Flux.velocity,add_zero]
  exact torque_apply (base s d).angle R x i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Shell
end
