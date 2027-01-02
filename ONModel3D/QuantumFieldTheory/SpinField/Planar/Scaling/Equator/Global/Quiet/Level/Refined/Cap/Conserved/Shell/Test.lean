module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Shell.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Shell.Signal

/-! Constant and linear velocity tests transform under one and two vector indices, respectively. Both use the same shell gradient. -/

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


variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Test (s : System Q Δ) (d : ℝ)
    (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  motion : Motion E
  value : Point 2 → E →ₗ[ℝ] Triple.Space (Primary G₀ Δ d)
  move : ∀ {B : Tensor} (hB : B.transpose * B = 1) (u : E) (x : Point 2),
    value (B.mulVec x) (motion.move B hB u) =
      (base s d).next.move B hB (value x u)
  cost : ∀ {n : ℕ} (m : Fin 2) (l : Fin n → Fin 2) {z : Config 2 n}, Good z →
    ∀ u, Integrable (fun x => signal (Fin.cons m l) (Flux.exterior z) x (value x u))

def constant (d : ℝ) : Test s d (Triple.Space (Primary G₀ Δ d)) where
  motion := (base s d).next
  value _ := LinearMap.id
  move _ _ _ := rfl
  cost m l z hz u := by
    simp only [LinearMap.id_apply]
    simpa only [one_mul] using!
      integrable s (Fin.cons m l) (Flux.exterior_inj hz) (interior_bell hz)
        u (continuous_const (y := (1:ℝ)))

def applyPosition (x : Point 2) : Triple.Space E →ₗ[ℝ] E where
  toFun u := ∑ i, x i • u i
  map_add' u v := by simp [smul_add,Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [PiLp.smul_apply,RingHom.id_apply,Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => smul_comm _ _ _

theorem linear_move (M : Motion E) (hB : B.transpose * B = 1) (u : Triple.Space E)
    (x : Point 2) :
    applyPosition (B.mulVec x) (M.next.move B hB u) = M.move B hB (applyPosition x u) :=
  Triple.carry_linear B (M.move B hB) u x hB

theorem base_move (hB : B.transpose * B = 1) (u : T₀) :
    (base s d).next.move B hB u = Triple.carry B (frame s hB) u := rfl

def linear (d : ℝ) : Test s d (Triple.Space (Triple.Space (Primary G₀ Δ d))) where
  motion := (base s d).next.next
  value := applyPosition
  move hB u x := linear_move (base s d).next hB u x
  cost m l z hz u := by
    have he (x : Point 2) :
        signal (Fin.cons m l) (Flux.exterior z) x (applyPosition x u) =
        ∑ i, x i * signal (Fin.cons m l) (Flux.exterior z) x (u i) := by
      change signal _ _ _ (∑ i, x i • u i) = _
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
    simp_rw [he]
    exact integrable_finsetSum _ fun i _ =>
      integrable s (Fin.cons m l) (Flux.exterior_inj hz) (interior_bell hz) _ (continuous_apply i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Shell
end
