module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Dyad.Limit
import Mathlib.Tactic.Linarith

/-! The odd Ward identity annihilates the sum of the two same-colour position derivatives of every radial coefficient of energy at most four. -/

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


def row (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ) (m : Fin 2) (u : Space G Δ)
    (x : Config 2 2) := (⟪u,inside G Δ m x⟫:ℂ)

def Flat (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ) (k : ℕ) (m : Fin 2) : Prop :=
  ∀ (x : Config 2 2), Good x → ∀ u ∈ Band G Δ 4,
    (∑ i : Fin 2, jet (axis 0) (axis 1) k (fun p => row G Δ m u (Pulse.shift x i p)) 0) = 0

include hc hb in
theorem flat (hw : Pulse.Identity G k m) (hk : Odd k) (hk' : 2 ≤ k)
    (hr : Centered G Δ) (hΔ : 1/2 < Δ) : Flat G Δ k m := by
  have hk'' : 3 ≤ k := by
    obtain ⟨l,hl⟩ := hk
    omega
  have hp : 4 < (k:ℝ)+2*Δ := by
    have h : (3:ℝ) ≤ k := by exact_mod_cast hk''
    linarith only [h,hΔ]
  intro x hx u hu
  have hs : ContDiffAt ℝ ∞ (inside G Δ m) x := state_smooth hc _ hx
  simp only [row,← real_inner_comm u]
  rw [← total_read k hs]
  have h₁ : ⟪(total k (inside G Δ m) x).1,u⟫ = 0 :=
    (real_inner_comm _ _).trans (orthogonal hc hb hw hk hr hp hx false hu)
  have h₂ : ⟪(total k (inside G Δ m) x).2,u⟫ = 0 :=
    (real_inner_comm _ _).trans (orthogonal hc hb hw hk hr hp hx true hu)
  simp only [Ray.read,h₁,h₂,Complex.ofReal_zero,mul_zero,add_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Dyad
end
