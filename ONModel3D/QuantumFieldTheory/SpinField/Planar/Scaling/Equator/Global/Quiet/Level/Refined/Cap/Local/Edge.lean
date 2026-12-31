module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Local.Rail
import Mathlib.Tactic.Linarith

/-! Domain of the three rail terms. The empty-set reading is
also affine on this domain, without making a choice of matrix
approximation for the empty-set algebra. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Local

open UniqueCFT.Entropy.PulseWord.Algebra
open Corner.Mix (Together Admissible reading)
open Read.Mix (direction direction_unit norm_direction)
open Refined.Form (Measured)
open Belt (Paid)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {P Q R E : VonNeumannAlgebra H} {x y u v Ω : H}

theorem ready (hq : Q ≤ R) (hΩ : ‖Ω‖ = 1) (h : x ≠ 0 → Paid (direction x) P Q R)
    (a : Admissible R x Ω) : Ready P Q R x Ω :=
  ⟨⟨a.mono hΩ hq,fun hx => (h hx).left⟩,⟨a,fun hx => (h hx).right⟩,
    ⟨a,fun hx => (h hx).left.mono (norm_direction hx) le_rfl (anti hq)⟩⟩

theorem paid_opposite (hp : P ≤ Q) (hq : Q ≤ R) (hx : ‖x‖ = 1) (h : Paid x P Q R) :
    Paid x R.commutant Q.commutant P.commutant := by
  refine ⟨?_,?_⟩
  · rw [VonNeumannAlgebra.commutant_commutant]
    exact h.right.swap hx (show Apart R.commutant Q from anti hq).symm
  rw [VonNeumannAlgebra.commutant_commutant]
  exact h.left.swap hx (show Apart Q.commutant P from anti hp).symm

private theorem self_join (E : VonNeumannAlgebra H) : join E E = E :=
  (join_le.mpr ⟨le_rfl,le_rfl⟩).antisymm (le_join_left ..)

private theorem empty_pair (hPQ : P ≤ Q) (hΩ : ‖Ω‖ = 1) (hp : E ≤ P) (hq : Apart E Q)
    (h : Ready P Q R x Ω) : Form.Pair E E x Ω := by
  refine ⟨?_,fun hx => ?_⟩
  · rw [self_join]
    exact h.inner.relative.mono hΩ (hp.trans hPQ)
  have hf : FiniteInfo (direction x) P Q.commutant := h.inner.measured hx
  exact hf.mono (norm_direction hx) hp hq

private theorem empty_eq (m : Approximable E) (h : Apart E E) (hf : Form.Pair E E x Ω) :
    Form.joint E E x Ω = Corner.Mix.reading E x Ω := by
  have he : Read.Mix.value E E x = 0 := by
    by_cases hx : x = 0
    · rw [hx,Read.Mix.value_zero]
    rw [Read.Mix.value,Parity.empty_information (norm_direction hx) m h h (hf.measured hx),mul_zero]
  rw [Form.joint,he,self_join,zero_add,add_sub_cancel_right]

theorem empty_sum [TopologicalSpace.SeparableSpace H]
    (h : Ladder P Q R Ω) (hΩ : ‖Ω‖ = 1) (hp : E ≤ P) (hq : Apart E Q)
    (m : Approximable E) (e : Together R x y u v)
    (a : Ready P Q R x Ω) (b : Ready P Q R y Ω) (c : Ready P Q R u Ω) (d : Ready P Q R v Ω) :
    Corner.Mix.reading E x Ω + Corner.Mix.reading E y Ω = Corner.Mix.reading E u Ω + Corner.Mix.reading E v Ω := by
  have ht : Apart E E := hq.mono le_rfl (hp.trans h.first)
  have hl : join E E ≤ R := (self_join E).le.trans (hp.trans (h.first.trans h.last))
  have hh {z : H} (hz : Ready P Q R z Ω) := empty_pair h.first hΩ hp hq hz
  have hs := Form.pair_sum m m ht (e.mono hl) hΩ (hh a) (hh b) (hh c) (hh d)
  rwa [empty_eq m ht (hh a),empty_eq m ht (hh b),empty_eq m ht (hh c),empty_eq m ht (hh d)] at hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Local
