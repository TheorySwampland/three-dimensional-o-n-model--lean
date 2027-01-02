module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Period.Pair

/-! Recenter the ordinary factor in a product of two readings taken at the same signed time. The second factor can depend on that time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Period

open Filter Finset Meet Selection.Path Selection.Path.Series Network
open Lag.Ordinary
open scoped Topology

variable {X A B C : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C]
    {l : Filter ℕ} {w : ℕ → ℝ} {v : Family ℕ X X} {k : ℕ}
    {P : Family ℕ X (Flow.Seq A)} {Q : Family ℕ X (Flow.Seq B)}
    {D : ℕ → Family ℕ X A} {H : ℕ → Family ℕ X B}
    (M : A →L[ℝ] B →L[ℝ] C)

set_option maxHeartbeats 1100000

private theorem pair_block {n a b : ℕ} (h : a+b = n) (p : X [×a]→L[ℝ] Flow.Seq A)
    (q : X [×b]→L[ℝ] Flow.Seq B) (u : X [×a]→L[ℝ] A) (v : X [×b]→L[ℝ] B)
    (k i : ℕ) (hp : ∀ z, p z i = discount (2*k) i • u z)
    (hq : ∀ z, q z i = discount (2*k) i • v z) (x : Fin n → X) :
    Series.block (pair M k) h p q x i = discount k i • Series.block M h u v x := by
  let e : Fin a ⊕ Fin b ≃ Fin n := finSumFinEquiv.trans (finCongr h)
  let z := (x ∘ e) ∘ Sum.inl
  let z' := (x ∘ e) ∘ Sum.inr
  change pair M k (p z) (q z') i = discount k i • M (u z) (v z')
  rw [pair_apply,hp,hq,map_smul,map_smul,_root_.smul_apply,smul_smul,smul_smul,
    rebate_discount]

theorem pair_encoded (hp : Encodes (2*k) D P) (hq : Encodes (2*k) H Q) :
    Encodes k (fun i => Series.product M (D i) (H i)) (Series.product (pair M k) P Q) := by
  intro s n x i
  change Flow.Seq.eval i (Series.product (pair M k) P Q s n x) =
    discount k i • Series.product M (D i) (H i) s n x
  simp only [Series.product,_root_.sum_apply,map_sum,Finset.smul_sum]
  refine sum_congr rfl fun j hj => ?_
  have he := Nat.le_of_lt_succ (mem_range.mp hj)
  rw [dite_eq_left he,dite_eq_left he]
  exact pair_block M (Nat.add_sub_of_le he) _ _ _ _ k i (fun z => hp s j z i)
    (fun z => hq s (n-j) z i) x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Period
end
