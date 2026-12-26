module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Balance.Sum
import Mathlib.Tactic

/-! Integrability of the finite-mesh quantities on the prescribed support,
including the sharp indicator of a large count. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Balance

open MeasureTheory Four.Stream Finset
open Leaf (Side)

variable {N : ℕ+} {V E : Type} {m n k : ℕ} {b K R : ℝ}

theorem continuous_innovation (rev : Bool) (j : Fin m) (i : Index E) :
    Continuous (fun ω : World N V E m => Mesh.innovation rev j ω.2 i) := by
  cases rev
  · exact (continuous_apply i).comp ((continuous_apply _).comp continuous_snd)
  exact (continuous_apply i).comp ((Mesh.continuous_residual _).comp continuous_snd)

variable [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (w : Difference.Window b K R) (G : Graph N V E) (a : E → ℝ)
    {ν : Measure (World N V E (2*n))} [IsProbabilityMeasure ν]
    (h : Support K R ν) (hn : 0 < n) {j : Fin (2*n)} (hj : j ∈ Ito.later n)

include w

theorem continuous_term (hn : 0 < n) (rev : Bool) {j : Fin (2*n)} (hj : j ∈ Ito.later n)
    (d : Index E) :
    ContinuousOn (fun ω : World N V E (2*n) =>
      field G a rev (Ito.time b n (node rev j)) (now ω (node rev j)) d *
        Mesh.innovation rev j ω.2 d) (box N V E (2*n) K R) :=
  ((continuous_field w G a (node_time w.hb hn hj rev) rev d).comp
    (continuous_snapshot _).continuousOn (fun _ hw => snapshot_mem hw (node_le rev j))).mul
      (continuous_innovation rev j _).continuousOn

include h

theorem integrable_charge (hk : k ≤ 2*n) (hs : Ito.time b n k ∈ Ito.slab b) :
    Integrable (charge G a b k) ν :=
  h.integrable w.hR ((continuous_cost w G a hs).comp
    (continuous_snapshot k).continuousOn (fun _ hw => snapshot_mem hw hk))

theorem integrable_start :
    Integrable (fun ω => G.gain a (b/2) (now ω n)) ν :=
  h.integrable w.hR ((continuous_gain w G a
    (show b/2 ∈ Ito.slab b from ⟨le_rfl,(half_lt_self w.hb).le⟩)).comp
      (continuous_snapshot n).continuousOn (fun _ hw => snapshot_mem hw (by omega)))

include hn

theorem integrable_error :
    Integrable (fun ω => Flow.error G a ω.1 b n ω.2) ν :=
  h.integrable w.hR ((Flow.continuous_error G a w.hb w.hK8 hn).mono (fun _ hw => hw.1))

theorem integrable_bill (rev : Bool) : Integrable (bill G a b rev) ν :=
  integrable_finsetSum _ fun j hj => integrable_charge w G a h (node_le rev j)
    (node_time w.hb hn hj rev)

theorem integrable_total : Integrable (total G a b) ν := integrable_bill w G a h hn false

theorem integrable_noise (rev : Bool) : Integrable (noise G a b rev) ν :=
  h.integrable w.hR (continuousOn_finsetSum _ fun _ hj =>
    continuousOn_finsetSum _ fun d _ => continuous_term w G a hn rev hj d)

theorem integrable_largeTerm (rev : Bool) (hj : j ∈ Ito.later n) (i : Side E) :
    Integrable (largeTerm G a b rev j i) ν := by
  let k := node rev j
  let s := Ito.time b n k
  let f (ω : World N V E (2*n)) := ∑ l, field G a rev s (now ω k) (Flow.axis i l) *
    Mesh.innovation rev j ω.2 (Flow.axis i l)
  have hi : Integrable f ν :=
    h.integrable w.hR (continuousOn_finsetSum univ fun l _ =>
      continuous_term w G a hn rev hj (Flow.axis i l))
  have hs := node_time w.hb hn hj rev
  have hu := ((Difference.continuous_terminal G a (w.pos hs) i).comp
    (View.continuous_record G s)).comp
      (continuous_snapshot (N := N) (V := V) (E := E) (m := 2*n) k)
  have hm := measurableSet_lt (measurable_const (a := b⁻¹)) hu.measurable
  refine (hi.indicator hm).congr ?_
  filter_upwards [h.ae] with ω hω
  have hw := snapshot_mem hω (node_le rev j)
  have ht := w.box G hs hw.1 hw.2
  simp only [Set.indicator, Set.mem_ofPred_eq, Function.comp_apply, snapshot,
    Difference.terminal_record G a ht, largeTerm, f, s, k]

theorem integrable_tail (rev : Bool) : Integrable (tail G a b rev) ν :=
  integrable_finsetSum _ fun _ hj => integrable_finsetSum _ fun i _ =>
    integrable_largeTerm w G a h hn rev hj i

theorem integrable_moderate (rev : Bool) : Integrable (moderate G a b rev) ν :=
  ((integrable_noise w G a h hn rev).sub (integrable_tail w G a h hn rev)).const_mul _

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Balance
end
