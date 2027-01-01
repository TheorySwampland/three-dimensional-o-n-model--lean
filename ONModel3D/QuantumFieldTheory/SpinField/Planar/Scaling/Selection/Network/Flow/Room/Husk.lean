module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Leaf
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Terminal
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The contact chain and the dual template in the same cleared sphere are legal, including the contact sample with an outer wall. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room

open Real (exp log)
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open Volume (unitVolume unitVolume_pos)
open Filter
open scoped Classical

variable {A B C D E K L M R r d a c ε : ℝ} {k l m n i j : ℕ} {q s : Sphere}
    {u v w : Family}
variable {κ : Type} {F : Frame κ} {b : Fin F.ends.count} {z : Fin w.1}
variable {N : Tuning κ}
open scoped Topology

variable {d₀ : Fin 2}

theorem Margins.husk_eq (h : Margins F N) (w : Family) (q : Sphere) (d₀ : Fin 2) (n : ℕ) :
    F.husk N ((w,q,d₀),n) = join w (join (ring (bottom F.ratio q n) n)
      (leafAt F N (bottom F.ratio q n) d₀)) := by
  simp only [Frame.husk,h.core_eq]
  rfl

theorem Margins.husk_proper (h : Margins F N) (hf : Fit F)
    (hc : ClearAt F w q) (d₀ : Fin 2) (n : ℕ) : Proper F (F.husk N ((w,q,d₀),n)) := by
  let s := bottom F.ratio q n
  have hs : ∃ p : ℤ, s.2.val = F.period^p := power_bottom hc.power n
  have ht := proper_ring hs n
  have hu := leaf_proper N hs d₀
  have hl := line_in F.ratio_ge q n
  rw [h.husk_eq]
  refine hc.attach ⟨Legal.join ht.legal hu.legal
    (fun i j => (ring_inside (h.leaf_inside hf s d₀ j) n i).symm),
    Slot.tuned_join F ht.tuned hu.tuned⟩ ?_
  intro i
  cases i using Fin.addCases with
  | left i =>
    simp only [join,Fin.append_left]
    exact ring_local (of_fit hf) hl i
  | right i =>
    simp only [join,Fin.append_right]
    exact lt_of_lt_of_le ((h.leaf_inside hf s d₀ i).localAt (of_fit hf)) hl.le

theorem Ample.stem_proper (h : Ample F N K) (hf : Fit F) (hp : Slot.Placement F (1/3))
    (hc : ClearAt F w q) (d₀ : Fin 2) (i : Fin F.ends.count) (n : ℕ) :
    Proper F (F.stem N i ((w,q,d₀),n)) := by
  simp only [Frame.stem,h.margins.core_eq]
  exact (h.terminal hf hp hc).joined i n

theorem Margins.sample (h : Margins F N) (hf : Fit F) (hp : Slot.Placement F (1/3))
    (i : Fin F.ends.count) (d₀ : Fin 2) :
    ClearAt F (F.sample N i d₀).1 (F.sample N i d₀).2.1 := by
  have hu : ∃ p : ℤ, Frame.unit.2.val = F.period^p := ⟨0,(zpow_zero _).symm⟩
  simp only [Frame.sample,h.core_eq]
  refine ⟨(hf.outer i).legal _,tuned_pattern hp hu _,hu,fun j => Or.inl ?_⟩
  exact lt_trans (add_lt_add_left (show Frame.unit.2.val < 7/4*Frame.unit.2.val by
    have hx : 0 < Frame.unit.2.val := Frame.unit.2.property
    linarith only [hx]) _) (upper_template hf Frame.unit i j).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room
end
