module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Prefix.Folio
import Mathlib.Tactic.Ring

/-! The private history gives a chain of active prefix scores on the original table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset UniqueCFT.Report MeasureTheory StatisticalMechanics
open Recovery.Letter (Word Sensor)
open Tier (Route coarse duo)
open scoped Classical

variable {X F C A U : Type} [Fintype X] [Fintype F] [Fintype C] [Fintype A] [Fintype U]
    {N L : ℕ} {D : Sensor X 0 L} {P : Sensor F 0 L} {δ : ℝ}
    {p q : Law (Word X N)} {K : F → Law U} {b : U → A} {G : Book F U}

theorem Image.history_tail {π : X → F × C × U} {u : Law (Word F N)} {J : F → Law C}
    {K : C → Law U} (hp : Image p (tape u (extendBy J K)) (terminal π)) :
    Image p (tape (u.bind (batch J)) K) (terminal (Prod.snd ∘ π)) := by
  have he : (terminal (N := N) (Prod.snd ∘ π)) =
      (fun x => Prod.snd ∘ x) ∘ terminal π := rfl
  rw [he]
  exact hp.comp (tail_image u J K)

theorem Image.history_front {π : X → F × C × U} {u : Law (Word F N)} {J : F → Law C}
    {K : C → Law U} (hp : Image p (tape u (extendBy J K)) (terminal π)) :
    Image p (tape u J) (terminal fun x => ((π x).1,(π x).2.1)) := by
  have he : (terminal (N := N) fun x => ((π x).1,(π x).2.1)) = front ∘ terminal π := rfl
  rw [he]
  exact hp.comp (front_image u J K)

variable [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty F] [MeasurableSpace F] [MeasurableSingletonClass F]
    [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U] {r : Route A F}

set_option maxHeartbeats 500000 in
theorem Track.folio_pull (t : Track A r K b G) (hv : r.Valid P δ)
    {π : X → F × U} (h : Reads D (duo P K) π) {u v : Law (Word F N)}
    (hp : Image p (tape u K) (terminal π)) (hq : Image q (tape v K) (terminal π)) :
    Folio D δ p q (Prod.fst ∘ π) (b ∘ Prod.snd ∘ π) r.length
      (fun S x => G (box N) u (terminal π x) (box N) S -
        G (box N) v (terminal π x) (box N) S) := by
  induction t with
  | last K =>
    refine Folio.cons (h.chain (reads_first P K))
      (h.chain (reads_last (fun _ _ => rfl) P (K := K) (J := K) (b := id))) hv
      (.nil _) fun S x => ?_
    rw [Pi.zero_apply,Pi.zero_apply,add_zero]
    exact (branch_pull (a := Prod.fst ∘ π) (c := Prod.snd ∘ π) hp hq S x).symm
  | @next F C U _ _ _ _ _ _ _ _ _ _ _ _ J r K b G _ ih =>
    have hm : Tier.Masks P (coarse P J) δ ∧ r.Valid (coarse P J) δ := hv
    have ht := h.chain (reads_tail P J K)
    have he := ih (u := u.bind (batch J)) (v := v.bind (batch J)) (π := Prod.snd ∘ π) hm.2 ht
      hp.history_tail hq.history_tail
    refine Folio.cons (h.chain (reads_first P (extendBy J K)))
      (ht.chain (reads_first (coarse P J) K)) hm.1 he fun S x => ?_
    have hh := branch_pull (K := J) (u := u) (v := v) (a := Prod.fst ∘ π) (c := Prod.fst ∘ Prod.snd ∘ π)
      hp.history_front hq.history_front S x
    rw [hh]
    exact add_sub_add_comm ..

omit [Fintype X] in
theorem Track.folio (t : Track A r K b G) (hv : r.Valid P δ) (u v : Law (Word F N)) :
    Folio (duo P K) δ (tape u K) (tape v K) Prod.fst (b ∘ Prod.snd) r.length
      (fun S x => G (box N) u x (box N) S - G (box N) v x (box N) S) :=
  t.folio_pull hv (π := id) (u := u) (v := v) (fun _ _ _ => rfl)
    (Image.of_mean fun _ => rfl) (Image.of_mean fun _ => rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
