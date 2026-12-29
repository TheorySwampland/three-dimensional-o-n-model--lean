module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Push.Mark

/-! Pair each incoming private pattern with the coarse rule. The terms
without a mark give the entire hidden variable sum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Push

open Reference MeasureTheory Meet.Reading
open scoped RealInnerProductSpace Classical

variable {A : Type} [Fintype A]

open Stress
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Report
open Meet
open Finset

variable {m : ℕ} {K : Channel (width m) A}
    {W : Reader A} {Δ : ℝ} {S : Finset Site} {V : Field 2 → A → ℝ} {H : Field 2 → ℝ}

private theorem absorb (K : Channel (width m) A) (W : Reader A)
    (V : Field 2 → A → ℝ) (Δ : ℝ) (hs : 0 ∈ S)
    (x : ↥S → A) (ω : Field 2) (j : ↥K.cell) :
    (∑ w : ↥S → ↥K.cell → A,
      V (child Δ m ω j.val) (w ⟨0,hs⟩ j) /
        (cells K W Δ S ω ⟨0,hs⟩ j).mass (w ⟨0,hs⟩ j) *
          readout (cells K W Δ S ω) K.rule x w) =
      (∑ z : ↥K.cell → A, ((∏ k ∈ univ.erase j, (W.law (child Δ m ω k.val)).mass (z k)) *
        V (child Δ m ω j.val) (z j)) * (K.rule z).mass (x ⟨0,hs⟩)) *
      ∏ l ∈ univ.erase (⟨0,hs⟩ : ↥S),
        ((Sensor.step Δ K W).sensor.read ω l.val).mass (x l) := by
  rw [signed_one]
  refine congrArg₂ (· * ·) ?_ (prod_congr rfl fun l _ => conditionals K W Δ S x ω l)
  refine sum_congr rfl fun z _ => ?_
  refine congrArg (· * (K.rule z).mass (x ⟨0,hs⟩)) (congrArg (· * _) ?_)
  refine prod_congr rfl fun k _ => ?_
  unfold cells
  rw [central_address K hs]
  rfl

theorem combine (hc : Mixing.Interior K) (hs : 0 ∈ S) (W : Reader A)
    (H : Field 2 → ℝ) (V : Field 2 → A → ℝ) (Δ : ℝ)
    (x : ↥S → A) (ω : Field 2) :
    (∑ y : ↥(K.support S) → A, (∑ d ∈ box m,
      moved W H V (K.support S) y d (Sensor.D Δ m ω)) * (K.block S y).mass x) =
      blockField Δ m H ω * probability (Sensor.step Δ K W) S x ω +
        inserted (Sensor.step Δ K W) (G Δ K W V) S hs x ω := by
  let P := cells K W Δ S ω
  let i : ↥S := ⟨0,hs⟩
  let r := fun (w : ↥S → ↥K.cell → A) (j : ↥K.cell) =>
    V (child Δ m ω j.val) (w i j) / (P i j).mass (w i j)
  calc
    _ = ∑ w : ↥S → ↥K.cell → A,
        (blockField Δ m H ω + ∑ j, r w j) * readout P K.rule x w := by
      refine Fintype.sum_equiv (unpack hc S) _ _ fun y => ?_
      rw [moved_sum hc hs,mul_assoc,grouped hc]
    _ = _ := by
      simp only [add_mul,sum_add_distrib,sum_mul]
      rw [← mul_sum,independent,sum_comm]
      refine congrArg₂ (· + ·) (congrArg (_ * ·) ?_) ?_
      · exact prod_congr rfl fun l _ => conditionals K W Δ S x ω l
      unfold r P i
      simp_rw [absorb K W V Δ hs x ω]
      rw [← sum_mul]
      rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Push
end
