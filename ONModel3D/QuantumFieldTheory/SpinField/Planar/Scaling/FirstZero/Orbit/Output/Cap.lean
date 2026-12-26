module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Output.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Signal.Cap
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.TopPair.Cap
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Peak.Slab.Ends

/-! On one fixed sample, unequal allocations of the remote block
exceed the cap in one replica. The balanced allocation still obeys
charge neutrality separately on the two replicas. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Output

open Collision QFTInfra.Foundation
open Return (Tail)
open Replica (tags)
open Signal (Clean contract couple)
open Pole (tip_norm)

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}
    {k : ℕ} {P N : List (Bool × Point 2)}

theorem neutral (U : Tail) (h : Regular ν z Δ) (hg : GridLimit ν z (powerKernel Δ))
    {R : ℝ} (hr : 10 ≤ R) (hc : Clean P N) (c : Bool) (i j l : ℕ)
    (hne : i+j+(tags c P).length ≠ (tags c N).length+l) :
    continuum U ν z Δ R P N c i j l = 0 := by
  have he := Peak.slab_disjoint hr (hc c).2 (hc c).1 i j l
  rw [continuum, joint_unbalanced U h hg he, zero_div]
  simpa only [List.length_append, List.length_replicate] using hne

variable {U : Tail}

theorem continuum_cap (h : Sample ν S z μ Δ U) {d : ℕ} (hd : Terminal.Degree (unitReading μ) d)
    {R : ℝ} (hr : 10 ≤ R) (hc : Clean P N) (c : Bool) {l : ℕ} (hl : d < l) (i j : ℕ) :
    continuum U ν z Δ R P N c i j l = 0 := by
  have he := (List.disjoint_append_right.mp (Peak.slab_disjoint hr (hc c).2 (hc c).1 i j l)).1
  rw [continuum, TopPair.remote_cap h hd hr _ he hl, zero_div]
  intro x hx
  rw [List.append_assoc _ (tags c P)] at hx
  rcases List.mem_append.mp hx with hx | hx
  · rcases List.mem_append.mp hx with hx | hx
    · rw [List.eq_of_mem_replicate hx, norm_zero]
      norm_num
    rw [List.eq_of_mem_replicate hx, tip_norm]
    norm_num
  exact ((hc c).2 x hx).2.2

theorem contract_cap (h : Sample ν S z μ Δ U) (hd : Terminal.Degree (unitReading μ) (k+2))
    {R : ℝ} (hr : 10 ≤ R) (hc : Clean P N) (v w : ℝ × ℝ) :
    contract k v w (continuum U ν z Δ R P N) =
      Projection.remoteWeight (k+2) * couple k v w (continuum U ν z Δ R P N) (k+2) (k+2) := by
  rw [contract, Finset.sum_eq_single_of_mem (k+2) (Finset.mem_range.mpr (by omega))]
  · rw [show 2*(k+2)-(k+2) = k+2 by omega, Projection.remoteWeight, div_mul_eq_mul_div]
  intro l _ hl
  have hz (i j p q : ℕ) :
      continuum U ν z Δ R P N true i p l *
        continuum U ν z Δ R P N false j q (2*(k+2)-l) = 0 := by
    rcases lt_or_gt_of_ne hl with hlt | hgt
    · rw [continuum_cap h hd hr hc false (by omega : k+2 < 2*(k+2)-l), mul_zero]
    rw [continuum_cap h hd hr hc true hgt, zero_mul]
  simp only [couple, Coupled.product, Evolution.combine, hz, mul_zero, add_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Output
