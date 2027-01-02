module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Dyad.Append
import Mathlib.Tactic.Ring

/-! The physical Ward sum pairs the same inner derivative with every exterior pair. This identity holds at each positive contraction parameter. -/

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


open Pulse (Identity derivative)
variable (h : Identity G k m)
include hc hb h

theorem balance (ht : UnitRadius t) (hx : Good x) (hy : Outside y) :
    Ray.read (total k (inside G Δ m) x).1 (total k (inside G Δ m) x).2
      (flow G Δ t (externalPair G Δ m y)) =
    -((t:ℂ)^k * Ray.read (total k (externalPair G Δ m) y).1 (total k (externalPair G Δ m) y).2
      (flow G Δ t (inside G Δ m x))) := by
  have hm := hx.shrink ht.1 ht.2
  have hs : (∑ i : Fin (2+2), derivative G k m (Fin.append (t • x) y) i) = 0 := by
    let u := Fin.append (t • x) y
    exact h (n := 3) u (hy.inj hm) (hy.append_ne hm)
  rw [Fin.sum_univ_add] at hs
  have hf : ContDiffAt ℝ ∞ (inside G Δ m) x := state_smooth hc _ hx
  rw [total_read k hf,total_read k (outside_smooth hc m hy)]
  simp only [inner_term hc hb m _ k ht hx hy,outer_term hc hb m _ k ht hx hy,
    ← Finset.mul_sum]
  rw [eq_neg_of_add_eq_zero_left hs]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Dyad
end
