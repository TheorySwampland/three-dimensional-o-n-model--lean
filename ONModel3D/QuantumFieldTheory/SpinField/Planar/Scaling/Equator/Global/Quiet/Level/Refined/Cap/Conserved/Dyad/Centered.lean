module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Dyad.Vacuum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Symmetry.Physical.Vacuum.Sector
import Mathlib.Tactic.Ring

/-! Remove the exact vacuum component of the pair. Its remaining radial norm has exponent twice the magnetic dimension at the same selected cluster. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Dyad

open Critical QFTInfra.Foundation QFTInfra.CFT Filter
open Stress (Tensor magneticExtension)
open Stress.Geometry Stress.Insertion.Radial
open Stress.Multiple.Expansion (outerState outerState_pair)
open Selection.Letter.Packet.Field.Radial (System)
open Equator.Rigid (normalizedKernel)
open Ray (jet)
open Pulse (shift_zero shift_smooth label)
open scoped Topology ContDiff RealInnerProductSpace

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ t : ℝ} {m i : Fin 2}
    {k : ℕ} {x y z : Config 2 2} {p : Point 2}
variable (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)


open Selection.Network.Flow (Spectrum)
open Selection.Letter.Packet.Field.Annulus.Symmetry (action halfTurn)
open Selection.Letter.Packet.Field.Annulus.Symmetry.Physical (Sample half_state)
open Selection.Letter.Packet.Field.Annulus.Symmetry.Physical.Vacuum
  (decay half_vacuum norm_one empty_fixed)
variable {ν : Collision.State} {Q : FieldLaw 2}
    (s : System Q Δ) (h : Spectrum Q Δ) (a : Sample ν (normalizedKernel Q))
local notation "G₀" => magneticExtension (normalizedKernel Q)

def rest (v : Space G Δ) := v - ⟪v,vac G Δ⟫ • vac G Δ

def Centered (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ) : Prop :=
  Eigen G Δ 0 (vac G Δ) ∧
  ∀ (m : Fin 2) (x : Config 2 2), Good x → ∀ t, UnitRadius t →
    ‖flow G Δ t (rest (inside G Δ m x))‖ ≤ t^(2*Δ) * ‖rest (inside G Δ m x)‖

include s h a in
theorem centered : Centered G₀ Δ := by
  refine ⟨empty_fixed s,?_⟩
  intro m x hx t ht
  refine decay s h.orthogonal a h.positive ?_ ?_ ht
  · have he : action s h.orthogonal halfTurn (vac G₀ Δ) = vac G₀ Δ :=
      half_vacuum s h.orthogonal
    rw [rest,map_sub,map_smul,he,inside,half_state s h.orthogonal _ hx]
    norm_num
  change ⟪rest (inside G₀ Δ m x),vac G₀ Δ⟫ = 0
  have hv : ⟪vac G₀ Δ,vac G₀ Δ⟫ = 1 := norm_one s
  rw [rest,inner_sub_left,real_inner_smul_left,hv,mul_one,sub_self]

theorem rest_read (h : Centered G Δ) (m : Fin 2) (hy : Outside y) (hk : Odd k)
    (v : Space G Δ) (ht : UnitRadius t) (hc : G.IsConformal (fun _ => Δ)) :
    Ray.read (total k (externalPair G Δ m) y).1 (total k (externalPair G Δ m) y).2
        (flow G Δ t (rest v)) =
    Ray.read (total k (externalPair G Δ m) y).1 (total k (externalPair G Δ m) y).2
        (flow G Δ t v) := by
  have hz := vacuum_zero hc m hy hk
  have h₁ := congrArg Complex.re hz
  have h₂ := congrArg Complex.im hz
  rw [Ray.read_re,Complex.zero_re] at h₁
  rw [Ray.read_im,Complex.zero_im] at h₂
  simp only [rest,map_sub,map_smul,h.1 t ht,Real.rpow_zero,one_smul,Ray.read,
    inner_sub_right,real_inner_smul_right,h₁,h₂,mul_zero,sub_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Dyad
end
