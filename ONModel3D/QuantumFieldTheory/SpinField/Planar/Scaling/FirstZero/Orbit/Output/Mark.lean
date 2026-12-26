module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Output.General
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Output.Cap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Signal.Algebra

/-! Allocate the two marks to the replicas after imposing the common
remote cap. Equal orientations give the same negative product. Opposite
orientations exchange the two marked words in the diagonal expression. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Output

open Collision QFTInfra.Foundation
open Return (Tail)
open Collision.Signal (contract couple clean_pair scale diagonal two_marks balanced diagonal_add)
open Collision.Projection (remoteWeight lead tail)

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
    {Γ : Ring.Gauge} {Δ : ℝ} {U : Tail} {k : ℕ}

theorem marked_eq_at (h : SampleAt ν S z μ Γ U) (hd : Terminal.Degree (unitReading μ) (k+2))
    {s : ℝ} (hs : s ≠ 0)
    {R : ℝ} (hr : 10 ≤ R) {x y : Point 2}
    (hx : 0 < x 0 ∧ x 0 < 1 ∧ ‖x‖ ≤ 2) (hy : 0 < y 0 ∧ y 0 < 1 ∧ ‖y‖ ≤ 2)
    (hne : x ≠ y) :
    markedAt U ν z Γ k s R x y = scale k * TopPair.responseAt U ν z Γ R (k+2) x y := by
  let F (o p : Bool) := continuumAt U ν z Γ R [(o,x),(p,y)] [(!o,x),(!p,y)]
  let A := TopPair.markAt U ν z Γ R (k+2) x y
  let B := TopPair.markAt U ν z Γ R (k+2) y x
  have hcap (o p : Bool) :
      contract k (lead s) (tail s) (F o p) =
        remoteWeight (k+2) * couple k (lead s) (tail s) (F o p) (k+2) (k+2) :=
    contract_cap_at h hd hr (clean_pair hx hy hne o p) _ _
  have hsame (o : Bool) :
      couple k (lead s) (tail s) (F o o) (k+2) (k+2) =
        -TopPair.sameAt U ν z Γ R (k+2) x y := by
    have hz (i j : ℕ) (hij : i+j ≠ k) : F o o o i j (k+2) = 0 := by
      refine neutral_at U h.toSeparatedBound Γ hr (clean_pair hx hy hne o o) o i j _ ?_
      cases o <;> simp [Replica.tags] <;> omega
    rw [two_marks o hz]
    cases o <;> simp [F,continuumAt,Replica.tags,TopPair.sameAt]
  have hopp (o : Bool) :
      couple k (lead s) (tail s) (F o (!o)) (k+2) (k+2) =
        if o then diagonal A B else diagonal B A := by
    have hz (c : Bool) (i j : ℕ) (hij : i+j ≠ k+2) : F o (!o) c i j (k+2) = 0 := by
      refine neutral_at U h.toSeparatedBound Γ hr (clean_pair hx hy hne o (!o)) c i j _ ?_
      cases c <;> cases o <;> simp [Replica.tags] <;> omega
    rw [balanced hs hz]
    cases o <;> rfl
  have ht : couple k (lead s) (tail s) (F true false) (k+2) (k+2) = diagonal A B := hopp true
  have hf : couple k (lead s) (tail s) (F false true) (k+2) (k+2) = diagonal B A := hopp false
  change Projection.coefficient k * (∑ o : Bool, ∑ p : Bool, contract k (lead s) (tail s) (F o p)) = _
  simp only [Fintype.sum_bool,hcap,hsame,ht,hf,scale,TopPair.responseAt,← diagonal_add]
  dsimp only [A,B]
  ring

theorem marked_eq (h : Sample ν S z μ Δ U) (hd : Terminal.Degree (unitReading μ) (k+2))
    {s : ℝ} (hs : s ≠ 0)
    {R : ℝ} (hr : 10 ≤ R) {x y : Point 2}
    (hx : 0 < x 0 ∧ x 0 < 1 ∧ ‖x‖ ≤ 2) (hy : 0 < y 0 ∧ y 0 < 1 ∧ ‖y‖ ≤ 2)
    (hne : x ≠ y) :
    marked U ν z Δ k s R x y = scale k * TopPair.response U ν z Δ R (k+2) x y :=
  marked_eq_at h.general hd hs hr hx hy hne

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Output
