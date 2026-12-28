module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Arrival.Bounds
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Survive.Clock
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.State.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Mix

/-! Comparison at positive entrances. The last predecessor has positive
initial radius, so erased vertices need no local edge bound. The same
panel estimate applies whether the incoming row is positive or zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain

open Filter MeasureTheory NonGaussian Bridge Threshold
open Bridge.Prediction (region)
open Relative.Probe (frame_span)
open Long.Cone.State (arrival_start arrival_gap)
open scoped ENNReal

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {v M : ℕ} {d : ℝ}

namespace Arrival

variable {S : Arrival} {r : Demand} {P : ℕ → Prop}

theorem Ready.injective (h : S.Ready M v) (hM : 16 ≤ M) :
    Set.InjOn S.loc (↑(S.panel v) : Set S.I) := by
  intro i hi j hj he
  exact (h.left i (panel_subset hM (mem_panel.mp hi))).symm.trans
    ((congrArg S.P he).trans (h.left j (panel_subset hM (mem_panel.mp hj))))

theorem Ready.panel_bound (h : S.Ready M v) (hM : 16 ≤ M)
    (hν : IsFreeBoundaryState betaChi ν) (hb : S.Bounds ν v) :
    Panel ν v S.graph S.q S.loc (S.panel v) :=
  ⟨h.injective hM,fun _ hi _ hj => frame_span (mem_panel.mp hj) (mem_panel.mp hi),
    h.clean hM,hb.lower,hb.twice hν⟩

theorem lower_on (hν : IsFreeBoundaryState betaChi ν) (hM : 16 ≤ M)
    (hp : ∀ᶠ v in atTop, P v → Height.Local.outerRecord ν v)
    (hb : ∀ᶠ v in atTop, P v → ∀ S : Arrival, S.Ready M v → S.Wide r v → S.Bounds ν v) :
    LowerOn M r P := by
  obtain ⟨c,hc,hm⟩ := mean hν
  refine ⟨c,hc,?_⟩
  filter_upwards [hp,hb,hm] with i hj hk hl hi T ht hw b hx
  simpa only [row,Nat.cast_pow,Nat.cast_ofNat] using
    hl (hj hi) (ht.panel_bound hM hν (hk hi T ht hw)) T.a b hx

end Arrival

namespace Stage

variable {I E Ω : Type} [MeasurableSpace Ω] [Fintype I] [Fintype E] [DecidableEq I]
    {z : Stage I E Ω} {f h : z.Reading} {q : I → ℝ} {x : I}

private theorem stopped {g : Bridge.Graph I E} {a i j : I} {u : List I}
    (hq : 0 ≤ q) (hi : q i = 0) (F : Bridge.History I → ℝ≥0∞) :
    arrival g q a j (u ++ [i]) F = 0 := by
  unfold arrival
  split
  · rename_i hh
    have ht : ((u ++ [i]) ++ [j]).tail = (u ++ [i]).tail ++ [j] := by
      cases u <;> rfl
    have hf : finish a (u ++ [i]).tail = i := by
      cases u with
      | nil =>
        have : i = a := by simpa using hh
        exact this.symm
      | cons b w => rw [List.cons_append,List.tail_cons,finish_append]; rfl
    rw [ht,run_append,hf]
    suffices hz : ∀ G, run g a (u ++ [i]).tail (run g i [j] G) (Bridge.initial q) = 0 by
      rw [hz,ENNReal.zero_div]
    intro G
    apply nonpos_iff_eq_zero.mp
    rw [← run_zero g a (u ++ [i]).tail (Bridge.initial q)]
    refine run_mono g _ _ (show 0 ≤ (Bridge.initial q) 0 from hq) fun t _ ht _ _ => ?_
    have he : t 0 i ≤ 0 := (ht i).trans_eq hi
    simp [run_cons,hold,Set.Ioo_eq_empty_of_le he]
  rfl

/-- Only jumps beginning at a vertex with positive initial clock are
relevant. This allows the field vertex to be erased in place. -/
structure Separated (z : Stage I E Ω) (M : ℕ) : Prop where
  start : ∀ x ∈ z.ends, ¬z.hit x z.start
  jump : ∀ x ∈ z.ends, ∀ i, ¬z.hit x i → z.initial i ≠ 0 → ∀ j, z.graph.jump i j ≠ 0 →
    z.loc j ∉ region (z.loc x) (M*2^z.s.v)

theorem mix_outside (hz : z.Valid) (hs : z.Separated M)
    (hh : ∀ x ∈ z.ends, ∀ (e : z.Ticket x) q, z.Fresh x q →
      z.loc e.val.2 ∉ region (z.loc x) (M*2^z.s.v) → f x e q ≤ h x e q) :
    z.mix f ≤ z.mix h := by
  refine Finset.sum_le_sum fun i _ => tsum_le_tsum fun e => ?_
  have hx := z.pick_mem i
  by_cases hn : z.loc e.val.2 ∉ region (z.loc (z.pick i)) (M*2^z.s.v)
  · exact arrival_mono z.graph hz.nonnegative fun t ht ht' hu =>
      hh _ hx e (t 0) ⟨ht,ht',fun j hj => hu j (fun hm => e.property.2.1 j hm hj)⟩ hn
  refine le_of_eq_of_le ?_ zero_le
  rcases List.eq_nil_or_concat e.val.1 with hw|⟨w,b,hw⟩
  · rw [hw]
    refine arrival_start (fun he => hs.start _ hx ?_) _
    rw [he]
    exact e.property.1
  rw [List.concat_eq_append] at hw
  rw [hw]
  by_cases hb : z.initial b = 0
  · exact stopped hz.nonnegative hb _
  have hu : ¬z.hit (z.pick i) b := e.property.2.1 b (by rw [hw]; simp)
  exact arrival_gap (by_contra fun hj => hn (hs.jump _ hx b hu hb _ hj)) _

theorem Full.row_le (h : z.Full d) (hd : 0 < d) (hx : x ∈ z.ends) (hq : z.Fresh x q) (a : I) :
    row z.graph q a (z.panel x) 1 ≤ ENNReal.ofReal (1/d) * row z.graph q a (z.targets x) 1 := by
  rw [Marked.row_one _ q a _ hq.1,Marked.row_one _ q a _ hq.1,
    ← ENNReal.ofReal_mul (by positivity),one_div]
  exact ENNReal.ofReal_le_ofReal ((le_inv_mul_iff₀ hd).mpr (h _ hx _ hq _))

end Stage
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain
end
