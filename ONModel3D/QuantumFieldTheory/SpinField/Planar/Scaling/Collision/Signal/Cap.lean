module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Signal.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Peak.Cap
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Peak.Slab.Ends
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Result.Basic

/-! Each replica sees distinct marks in the open slab. The cap
eliminates every unequal allocation of the remote block. Charge
neutrality can then be applied separately to each surviving replica. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Signal

open QFTInfra.Foundation
open Replica (tags)
open Pole (tip tip_norm)

def Clean (P N : List (Bool × Point 2)) : Prop :=
  ∀ c : Bool, (tags c P ++ tags c N).Nodup ∧
    ∀ x ∈ tags c P ++ tags c N, 0 < x 0 ∧ x 0 < 1 ∧ ‖x‖ ≤ 2

theorem clean_empty : Clean [] [] := by simp [Clean, tags]

theorem clean_pair {x y : Point 2} (hx : 0 < x 0 ∧ x 0 < 1 ∧ ‖x‖ ≤ 2)
    (hy : 0 < y 0 ∧ y 0 < 1 ∧ ‖y‖ ≤ 2) (hne : x ≠ y) (o o' : Bool) :
    Clean [(o,x),(o',y)] [(!o,x),(!o',y)] := by
  intro c
  cases c <;> cases o <;> cases o' <;> simp [tags, hx, hy, hne, hne.symm]

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}
    {b : ℕ → ℝ} {k : ℕ} {P N : List (Bool × Point 2)}

theorem neutral (h : Regular ν z Δ) (hg : GridLimit ν z (powerKernel Δ))
    {R : ℝ} (hr : 10 ≤ R) (hc : Clean P N) (c : Bool) (i j l : ℕ)
    (hne : i+j+(tags c P).length ≠ (tags c N).length+l) :
    continuum ν z Δ R P N c i j l = 0 := by
  have he := Peak.slab_disjoint hr (hc c).2 (hc c).1 i j l
  rw [continuum, Cloud.joint_unbalanced h hg he, zero_div]
  simpa only [List.length_append, List.length_replicate] using hne

theorem continuum_cap (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hb : CollisionLaw μ Δ b) {d : ℕ} (hd : Terminal.Degree b d)
    {R : ℝ} (hr : 10 ≤ R) (hc : Clean P N) (c : Bool) {l : ℕ} (hl : d < l) (i j : ℕ) :
    continuum ν z Δ R P N c i j l = 0 := by
  have he := (List.disjoint_append_right.mp (Peak.slab_disjoint hr (hc c).2 (hc c).1 i j l)).1
  rw [continuum, Peak.remote_cap h hg hb hd hr _ he hl, zero_div]
  intro x hx
  rw [List.append_assoc _ (tags c P)] at hx
  rcases List.mem_append.mp hx with hx | hx
  · rcases List.mem_append.mp hx with hx | hx
    · rw [List.eq_of_mem_replicate hx, norm_zero]
      norm_num
    rw [List.eq_of_mem_replicate hx, tip_norm]
    norm_num
  exact ((hc c).2 x hx).2.2

theorem contract_cap (h : Input ν S z μ Δ) (hg : GridLimit ν z (powerKernel Δ))
    (hb : CollisionLaw μ Δ b) (hd : Terminal.Degree b (k+2))
    {R : ℝ} (hr : 10 ≤ R) (hc : Clean P N) (v w : ℝ × ℝ) :
    contract k v w (continuum ν z Δ R P N) =
      Projection.remoteWeight (k+2) * couple k v w (continuum ν z Δ R P N) (k+2) (k+2) := by
  rw [contract, Finset.sum_eq_single_of_mem (k+2) (Finset.mem_range.mpr (by omega))]
  · rw [show 2*(k+2)-(k+2) = k+2 by omega, Projection.remoteWeight, div_mul_eq_mul_div]
  intro l _ hl
  have hz (i j p q : ℕ) :
      continuum ν z Δ R P N true i p l *
        continuum ν z Δ R P N false j q (2*(k+2)-l) = 0 := by
    rcases lt_or_gt_of_ne hl with hlt | hgt
    · rw [continuum_cap h hg hb hd hr hc false (by omega : k+2 < 2*(k+2)-l), mul_zero]
    rw [continuum_cap h hg hb hd hr hc true hgt, zero_mul]
  simp only [couple, Coupled.product, Evolution.combine, hz, mul_zero, add_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Signal
