module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Hull
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! An enclosing chain preserves the lattice and separates every remaining leg from the outer template. -/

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

structure Enclosure (F : Frame κ) (w : Family) (q : Sphere) : Prop where
  proper : Proper F w
  power : ∃ p : ℤ, q.2.val = F.period^p
  inside : ∀ i, Inside F.protect F.ratio.val q (w.2 i)

theorem Housed.enclosure (h : Housed F N w q) : Enclosure F w q :=
  ⟨h.proper,h.power,h.inside⟩

theorem power_resize (h : ∃ p : ℤ, q.2.val = F.period^p) :
    ∃ p : ℤ, (resize F.ratio q).2.val = F.period^p := by
  have hl := power_ratio F 1
  rw [pow_one] at hl
  exact power_mul hl h

theorem core_enclosure (hf : Fit F) (hp : Slot.Placement F (1/3))
    (hq : ∃ p : ℤ, q.2.val = F.period^p) (b : Fin F.ends.count) :
    Enclosure F ((F.ends.inner b).at F.ends.unit q) (resize F.ratio q) := by
  refine ⟨⟨(hf.inner b).legal q,tuned_pattern hp hq _⟩,power_resize hq,fun i => ?_⟩
  refine lt_trans (lower_template hf q b i) ?_
  rw [lt_div_iff₀ (of_fit hf).pos,mul_right_comm]
  exact mul_lt_mul_of_pos_right
    (show 3/4 * F.protect < F.ratio.val by nlinarith only [hf.one,hf.ratio])
    q.2.property

theorem Enclosure.wrap (h : Enclosure F w q) (n : ℕ) : Proper F (join w (ring q n)) := by
  have hr := proper_ring h.power n
  exact ⟨Legal.join h.proper.legal hr.legal (fun i => ring_inside (h.inside i) n),
    Slot.tuned_join F h.proper.tuned hr.tuned⟩

theorem Enclosure.local_at (h : Enclosure F w q) (hf : Fit F) (n : ℕ) :
    ∀ i, LocalAt F.protect F.ratio.val (top F.ratio q n) ((join w (ring q n)).2 i) := by
  have hl := line_out F.ratio_ge q n
  intro i
  cases i using Fin.addCases with
  | left i =>
    simp only [join,Fin.append_left]
    exact lt_of_lt_of_le ((h.inside i).localAt (of_fit hf)) hl.le
  | right i =>
    simp only [join,Fin.append_right]
    exact ring_local (of_fit hf) hl i

theorem clear_outer (hf : Fit F) (hp : Slot.Placement F (1/3))
    (hq : ∃ p : ℤ, q.2.val = F.period^p) (b : Fin F.ends.count) :
    ClearAt F ((F.ends.outer b).at F.ends.unit q) q := by
  refine ⟨(hf.outer b).legal _,tuned_pattern hp hq _,hq,fun i => Or.inl ?_⟩
  exact (add_lt_add_left (show q.2.val < 7/4*q.2.val by
    have h : 0 < q.2.val := q.2.property
    linarith only [h]) _).trans (upper_template hf q b i).1

theorem free_pair_right {v u w : Family} (h : FreePair A B w v) (g : FreePair A B w u) :
    FreePair A B w (join v u) := (h.swap.left g.swap).swap

theorem crown_proper (hf : Fit F) (hp : Slot.Placement F (1/3))
    (hq : ∃ p : ℤ, q.2.val = F.period^p) (w : Family) (b : Fin F.ends.count) (n : ℕ) :
    Proper F (F.crown b ((w,q),n)) := by
  have ht := clear_outer hf hp (power_top hq n) b
  have hr := proper_ring hq n
  change Proper F (reachOut F.ratio F.ends.unit (F.ends.outer b) (bottom F.ratio q 1) n)
  rw [crown_eq]
  exact ⟨Legal.join hr.legal ht.legal (fun i j =>
    ((ring_local (of_fit hf) (line_out F.ratio_ge q n) i).free (ht.clear j)).symm),
    Slot.tuned_join F hr.tuned ht.tuned⟩

theorem Enclosure.crown (h : Enclosure F w q) (hf : Fit F) (hp : Slot.Placement F (1/3))
    (b : Fin F.ends.count) (n : ℕ) :
    Proper F (join w (F.crown b ((w,q),n))) := by
  have hv := crown_proper hf hp h.power w b n
  refine ⟨Legal.join h.proper.legal hv.legal ?_,Slot.tuned_join F h.proper.tuned hv.tuned⟩
  change FreePair _ _ w (reachOut _ _ _ (bottom F.ratio q 1) n)
  rw [crown_eq]
  have ht := clear_outer hf hp (power_top h.power n) b
  refine free_pair_right (fun i => ring_inside (h.inside i) n) fun i j => ?_
  have hl : LocalAt F.protect F.ratio.val (top F.ratio q n) (w.2 i) :=
    lt_of_lt_of_le ((h.inside i).localAt (of_fit hf)) (line_out F.ratio_ge q n).le
  exact (hl.free (ht.clear j)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room
end
