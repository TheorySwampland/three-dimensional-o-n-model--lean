module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Basic.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Basic.Tags
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Basic.Shrink
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Basic.Separation

/-! Each split insertion contributes its sign twice. Simultaneous sign
reversal thus acts by conjugation before and after taking the limit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Basic

open Filter QFTInfra.Foundation
open scoped Topology ComplexConjugate

variable {A : Spin} {α Δ : ℝ} {K : Kernel}

private def netCharge : Marks →+ ℤ where
  toFun u := (u.1.card : ℤ) - u.2.card
  map_zero' := by simp
  map_add' u v := by
    simp only [Prod.fst_add, Prod.snd_add, Multiset.card_add, Nat.cast_add]
    ring

private theorem charge_tags {n : ℕ} (p : Fin n → Sign) (x : Config 2 n) :
    netCharge (tags p x) = ∑ i, (p i).charge := by
  rw [tags, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  cases p i <;> simp [netCharge, mark, Sign.charge]

private theorem charge_emit (w : Word) (h : Config 2 w.m) :
    netCharge (emit w h) = (∑ i, (w.p i).charge) + 2 * (∑ j, (w.q j).charge) := by
  simp only [emit, map_add, charge_tags, two_mul, add_assoc]

theorem neutral (hl : PairLimit A α K) (hs : SpinRule A Δ) :
    ∀ w : Word, w.Separated →
      (∑ i, (w.p i).charge) + 2 * (∑ j, (w.q j).charge) ≠ 0 → K w = 0 := by
  intro w hw hc
  refine tendsto_nhds_unique_of_eventuallyEq (hl w hw) tendsto_const_nhds ?_
  filter_upwards [emit_nodup hw] with h hn
  have hne : (emit w h).1.card ≠ (emit w h).2.card := by
    intro he
    apply hc
    rw [← charge_emit w h]
    change ((emit w h).1.card : ℤ) - (emit w h).2.card = 0
    rw [he, sub_self]
  simp only [read, hs.neutral _ hn hne, mul_zero]

theorem conjugate (hl : PairLimit A α K) (hs : SpinRule A Δ) :
    ∀ w : Word, w.Separated →
      K ⟨w.n, w.m, Sign.flip ∘ w.p, Sign.flip ∘ w.q, w.x, w.y⟩ = conj (K w) := by
  intro w hw
  let v : Word := ⟨w.n, w.m, Sign.flip ∘ w.p, Sign.flip ∘ w.q, w.x, w.y⟩
  have ht : Tendsto (fun h => conj (read A α w h)) (shrinking w.m) (𝓝 (conj (K w))) :=
    (Complex.continuous_conj.tendsto _).comp (hl w hw)
  refine tendsto_nhds_unique_of_eventuallyEq (hl v hw) ht ?_
  filter_upwards [emit_nodup (w := w) hw] with h hn
  have he : emit v h = (emit w h).swap := by
    simp only [v, emit, tags_flip, Prod.swap_add]
  change (weight α h : ℂ) * A (emit v h) = conj ((weight α h : ℂ) * A (emit w h))
  rw [he, hs.conjugate _ hn, map_mul, Complex.conj_ofReal]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Basic
