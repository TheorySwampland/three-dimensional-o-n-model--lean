module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Damage.Read
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.History.Recovery
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Recover.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.History.Mass

/-! Compare two stages of a common experiment. The reserve is
charged only for the lengths actually tested. No factor is paid
for a gap between successive tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Stage

open MeasureTheory NonGaussian Budget Height Height.Experiment Bridge
open scoped ENNReal

section
open Relative.Probe (frame frame_outside)
open Height.Local (near)
open scoped ENNReal Classical

variable {I E Ω : Type} [MeasurableSpace Ω] [Fintype I] {z w : Stage I E Ω} {x y b : I}

theorem mem_panel : b ∈ z.panel x ↔ z.loc b ∈ frame (z.loc x) z.s.v := by simp [panel]

theorem panel_hit (hk : 17 ≤ z.K) (hb : b ∈ z.panel x) : z.hit x b :=
  Local.centered (K := z.K) (x := z.loc b) (y := z.loc x)
    (frame_outside _ _ (mem_panel.mp hb)) (by norm_num; exact hk)

theorem sub_panel (hl : z.loc = w.loc)
    (he : tile w.s.v (w.loc x) = tile w.s.v (w.loc y))
    (hr : 4*2^z.s.v ≤ (2:ℕ)^w.s.v) : z.panel x ⊆ w.panel y := by
  intro b hb
  have hx := mem_panel.mp hb
  rw [hl] at hx
  exact mem_panel.mpr (Long.Stage.sub_region he (by omega : 16*2^z.s.v ≤ 7*2^w.s.v)
    (frame_outside _ _ hx))

theorem offset (t : ↥z.tiles) (hb : b ∈ z.panel (z.pick t)) :
    t.val - tile z.s.v (z.loc b) ∈ box (17+1) := by
  refine Long.History.index_offset (A := 17) (x := (z.loc b)) (n := z.s.v) (c := t.val) ?_
  rw [← z.pick_tile t]
  have hp := near (frame_outside _ _ (mem_panel.mp hb))
  refine ((inside_cell _ _).trans hp).mono ?_
  push_cast
  linarith only [show 0 < (2:ℝ)^z.s.v by positivity]

def descendants (z w : Stage I E Ω) (y : I) :=
  Finset.univ.filter fun t : ↥z.tiles => tile w.s.v (w.loc (z.pick t)) = tile w.s.v (w.loc y)

theorem overlap (S : Finset ↥z.tiles) (b : I) :
    (S.filter fun t => b ∈ z.panel (z.pick t)).card ≤ (box (17+1)).card := by
  refine Finset.card_le_card_of_injOn (fun t => t.val - tile z.s.v (z.loc b)) ?_ ?_
  · exact fun t ht => offset t (Finset.mem_filter.mp ht).2
  · exact fun i _ j _ he => Subtype.ext (sub_left_inj.mp he)

theorem cover (hl : z.loc = w.loc) (hr : 4*2^z.s.v ≤ (2:ℕ)^w.s.v) (y : I) (H : I → ℝ≥0∞) :
    (∑ t ∈ z.descendants w y, ∑ b ∈ z.panel (z.pick t), H b) ≤
      ((box (17+1)).card : ℝ≥0∞) * ∑ b ∈ w.panel y, H b := by
  have he (t) (ht : t ∈ z.descendants w y) : z.panel (z.pick t) =
      (w.panel y).filter fun b => b ∈ z.panel (z.pick t) := by
    ext b
    rw [Finset.mem_filter]
    exact ⟨fun hb => ⟨sub_panel hl (Finset.mem_filter.mp ht).2 hr hb,hb⟩,And.right⟩
  have hs (t) (ht : t ∈ z.descendants w y) : (∑ b ∈ z.panel (z.pick t), H b) =
      ∑ b ∈ w.panel y, if b ∈ z.panel (z.pick t) then H b else 0 := by
    rw [← Finset.sum_filter,← he t ht]
  rw [Finset.sum_congr rfl hs,Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_left (Nat.cast_le.mpr (overlap _ b)) _

end

variable {I E Ω : Type} [MeasurableSpace Ω]
    {z w : Stage I E Ω} {l : List Segment} {X : ℕ → ℝ}
    {η : ℝ} {k₀ k J N i j m : ℕ}

def atIndex (z : Stage I E Ω) (l : List Segment) (i : ℕ) (hi : i < l.length) :
    Stage I E Ω := {z with old := l.take i, s := l[i]}

structure Earlier (w z : Stage I E Ω) : Prop where
  valid : w.Valid
  graph : z.graph = w.graph
  initial : z.initial = w.initial
  start : z.start = w.start
  ends : z.ends = w.ends
  loc : z.loc = w.loc
  dominates : ∀ x u, z.atWord x u ≤ w.atWord x u

theorem earlier (hL : Admissible X η k₀ k J N l) (hr : 0 ≤ z.rate)
    (hi : i < l.length) (hj : j < l.length) (hji : j ≤ i) (hw : (z.atIndex l j hj).Valid) :
    (z.atIndex l j hj).Earlier (z.atIndex l i hi) := by
  refine ⟨hw,rfl,rfl,rfl,rfl,rfl,fun x u => lintegral_mono fun ω => ?_⟩
  exact Long.History.weight_le_ancestor (E := z.screens) (ω := ω) (ω' := ω)
    (b := x) (b' := x) (w := u) (w' := u) hL hr hi.le hji fun _ _ => Iff.rfl

variable [Fintype I] [Fintype E] [DecidableEq I]

theorem Earlier.terminal_le (h : w.Earlier z) {x y : I}
    (he : tile w.s.v (w.loc x) = tile w.s.v (w.loc y))
    (T : Finset I) (f : (I → ℝ) → ℝ≥0∞) :
    z.terminal x T f ≤ w.terminal y T f := by
  unfold terminal
  rw [h.graph,h.initial,h.start]
  exact Finset.sum_le_sum fun _ _ => tsum_le_tsum fun u =>
    mul_le_mul_left ((h.dominates x u).trans_eq (h.valid.word he u)) _

theorem reserve_mass (hL : Admissible X η k₀ k J N l)
    (h₀ : 0 < k₀) (hk : 0 < k) (hr : 0 ≤ z.rate)
    (hi : i < l.length) (hm : m ≤ i) :
    ∃ d ∈ Finset.Icc (m * min k₀ k) (m * max k₀ k),
      2^d * 2^l[i].v ≤ (2:ℕ)^l[i-m].v ∧
      (z.atIndex l (i-m) (by omega)).incoming ≤
        ENNReal.ofReal ((2:ℝ)^(z.rate*d)) * (z.atIndex l i hi).incoming := by
  let H := Height.mass z.law z.ends (ordinary z.graph z.initial z.start) z.rate l z.screens
  have hM (t : ℕ) (ht : t < l.length) :
      ENNReal.ofReal ((2:ℝ)^(-z.rate*((l[t].v:ℝ)-l[t].u))) * H t ≤ H (t+1) :=
    reserve_mul_mass_le ht hr (((hL.valid _ (List.getElem_mem ht)).lt h₀ hk).le)
  exact Long.History.lookback hL hM hi hm

omit [Fintype I] [Fintype E] [DecidableEq I] in
theorem Earlier.partition (h : w.Earlier z) (F : ↥z.tiles → ℝ≥0∞) :
    (∑ t : ↥z.tiles, F t) =
      ∑ i : ↥w.tiles, ∑ t ∈ z.descendants w (w.pick i), F t := by
  have he := Finset.sum_fiberwise_of_maps_to
    (g := fun t : ↥z.tiles => tile w.s.v (w.loc (z.pick t)))
    (s := Finset.univ) (t := w.tiles)
    (fun t _ => Finset.mem_image_of_mem _ (h.ends ▸ z.pick_mem t : z.pick t ∈ w.ends)) F
  rw [← Finset.sum_attach,Finset.attach_eq_univ] at he
  simp only [descendants,pick_tile]
  exact he.symm

theorem Full.all_le {c : ℝ} {y : I} (h : w.Full c) (hw : w.Valid) (hk : 17 ≤ w.K)
    (hc : 0 < c) (hy : y ∈ w.ends) :
    w.terminal y (w.panel y) 1 ≤
      ENNReal.ofReal (1/c) * w.terminal y (w.targets y) 1 := by
  have he : ∀ b ∈ w.panel y, w.hit y b := fun _ hb => panel_hit hk hb
  have ht : ∀ b ∈ w.targets y, w.hit y b := by
    intro b hb
    exact (enlarged_congr (Finset.mem_filter.mp hb).2).mp
      (enlarged_self ((by norm_num : (1:ℝ)/2 ≤ 8).trans hw.large) _ _)
  refine hw.compare (f := 1) measurable_const he ht _ ?_
  intro q hq a
  simp only [Marked.total_one w.graph hq.1]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => response_nonneg ..),
    ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => response_nonneg ..),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [one_div,← div_eq_inv_mul,le_div_iff₀' hc]
  exact h _ hy q hq a

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Stage
