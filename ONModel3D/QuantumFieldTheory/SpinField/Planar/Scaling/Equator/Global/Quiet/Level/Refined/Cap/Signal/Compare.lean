module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Signal.Rate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A common refinement prices a whole combination of states
without taking absolute values of the individual weights. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Signal

open Set Metric
open Refined.Cell (tile index Resolves algebra anchor envelope wide sheets Fine)
open Refined.Valuation (Grid edge_sub)
open Refined.Refinement (live mem_live forget lift Extends joined Length left right Ignores)
open Refined.Section (Radials Lines distance radial_grid)

variable {β ι κ : Type} [Fintype β] [Nonempty β] {c : β → ℝ} [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ]
    {T E : Set ℂ} {D : ι → Set ℂ} {L : κ → Set ℂ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {x : β → H} {Ω : H} {a b r u C : ℝ}
    {f : β → Finset (Finset ι) → ℝ} {g : β → Finset (Finset κ) → ℝ}

open Cap.Window (Panel)

theorem compare (p : ∀ i, Panel M (x i) Ω u a E T D (f i)) (q : ∀ i, Panel M (x i) Ω u b E T L (g i))
    (ha : a ≤ 2*b) (hb : b ≤ 2*a) (hl : Length E C) (hr : 0 ≤ r)
    (hc : Signal.Rate c M x Ω (envelope u) E T a b r)
    {l : β → Finset (Finset (ι ⊕ κ)) → ℝ}
    (t : ∀ i, Restricted (algebra M (envelope u) (Sum.elim D L)) (x i) Ω
      (Cell.apart (tile (envelope u) (Sum.elim D L)) (distance a b))
      (index (envelope u) (Sum.elim D L) T) (l i))
    (hi : ∀ i, Ignores (index (envelope u) (Sum.elim D L) T) (l i)) :
    |Window.read u a E D (mix c f) - Window.read u b E L (mix c g)| * min a b ≤ C * Boundary.multiplier 40 40 * r := by
  obtain ⟨j⟩ := ‹Nonempty β›
  have m := p j
  have n := q j
  let V := envelope u
  let W := Sum.elim D L
  let P := left D u a κ
  let Q := right L u b ι
  have w := joined m.chart n.chart
  have d : Extends M V D W Sum.inl := ⟨m.chart,w,fun _ => rfl⟩
  have e : Extends M V L W Sum.inr := ⟨n.chart,w,fun _ => rfl⟩
  have hp := Boundary.position d m.ratio m.step m.fine
  have hq := Boundary.position e n.ratio n.step n.fine
  have hx : Lines V W E a b P := radial_grid d m.radial m.step (.inl rfl)
  have hy : Lines V W E a b Q := radial_grid e n.radial n.step (.inr rfl)
  have hm : distance a b ≤ 3*(a/8) := mul_le_mul_of_nonneg_left (min_le_left ..) (by norm_num)
  have hn : distance a b ≤ 3*(b/8) := mul_le_mul_of_nonneg_left (min_le_right ..) (by norm_num)
  have h₁ : ∀ i j, P.separated i j → Cell.apart (tile V W) (distance a b) i j :=
    fun _ _ hi => d.apart hm _ _ (m.far _ _ hi)
  have h₂ : ∀ i j, Q.separated i j → Cell.apart (tile V W) (distance a b) i j :=
    fun _ _ hi => e.apart hn _ _ (n.far _ _ hi)
  obtain ⟨K,hk,hk'⟩ := hl (min a b) (lt_min m.step n.step)
    ((min_le_left ..).trans (by linarith only [m.small,m.step]))
  have hd := d.resolves m.disk
  have ht := d.resolves m.belt
  have hp' := hc.localized w ht t hd m.inside hp (le_max_left ..) (d.finer m.fine) h₂ hx hy
  have hq' := hc.localized w ht t hd n.inside hq (le_max_right ..) (e.finer n.fine) h₁ hy hx
  refine Refinement.price _ _ _ _ (restricted_position hp T) (restricted_position hq T) ha hb
    hd.opened _ (fun _ hj => hd.mem (Cell.anchor_mem (mem_live.mp (alive hj)))) hk hk' (support c hi) hr hp' hq' ?_
  have hd' (i : β) := Restricted.transfer d m.belt m.disk (p i).tested (t i) (p i).support
    (hi i) m.far (d.apart hm)
  have he' (i : β) := Restricted.transfer e n.belt n.disk (q i).tested (t i) (q i).support
    (hi i) n.far (e.apart hn)
  unfold Window.read
  rw [Signal.edge,Signal.edge]
  conv_lhs =>
    rhs; lhs; arg 1; arg 2; ext j; rw [hd' j]
  conv_lhs =>
    rhs; rhs; arg 1; arg 2; ext j; rw [he' j]
  rw [← Signal.edge,← Signal.edge]
  change 2 * (Valuation.edge (P.energy (mix c l)) _ / 2 -
      Valuation.edge (Q.energy (mix c l)) _ / 2) =
    Valuation.edge (Q.project (P.energy (mix c l))) (index V W E) -
      Valuation.edge (P.project (Q.energy (mix c l))) (index V W E)
  conv_rhs => rw [← Pi.sub_apply,← edge_sub,← P.compare Q,edge_sub,Pi.sub_apply]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Signal
end
