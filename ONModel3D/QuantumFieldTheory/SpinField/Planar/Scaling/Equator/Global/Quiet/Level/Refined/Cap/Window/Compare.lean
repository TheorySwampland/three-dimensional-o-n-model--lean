module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Window.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Section.Rates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The belt edge on any two comparable meshes differs by an
amount controlled by crossing windows. Only conditional tests on
the belt enter the common refinement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Window

open Set Metric
open Refined.Cell (tile index Resolves algebra anchor envelope wide sheets Fine)
open Refined.Valuation (Grid edge edge_sub)
open Refined.Refinement (live mem_live forget lift Extends joined Length left right Ignores)
open Refined.Section (Radials Lines distance radial_grid)

variable {ι κ : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq κ] [Fintype κ]
    {T E : Set ℂ} {D : ι → Set ℂ} {L : κ → Set ℂ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {x Ω : H} {a b r u C : ℝ}
    {f : Finset (Finset ι) → ℝ} {g : Finset (Finset κ) → ℝ}

structure Panel (M : Set ℂ → VonNeumannAlgebra H) (x Ω : H) (u a : ℝ)
    (E T : Set ℂ) (D : ι → Set ℂ) (f : Finset (Finset ι) → ℝ) : Prop where
  chart : Cell.Chart M (envelope u) D
  ratio : u ∈ Ioo (1:ℝ) 2
  step : 0 < a
  small : 24*a ≤ 1
  fine : Fine (tile (envelope u) D) (a/8)
  radial : Radials (envelope u) D a
  disk : Resolves (envelope u) D E
  belt : Resolves (envelope u) D T
  inside : Margin E T a
  tested : Restricted (algebra M (envelope u) D) x Ω (wide u a D) (index (envelope u) D T) f
  support : Ignores (index (envelope u) D T) f

def read (u a : ℝ) (E : Set ℂ) (D : ι → Set ℂ) (f : Finset (Finset ι) → ℝ) :=
  edge ((sheets u a D).energy f) (index (envelope u) D E) / 2

theorem Panel.far (m : Panel M x Ω u a E T D f) :
    ∀ i j, (sheets u a D).separated i j → wide u a D i j :=
  fun _ _ => Cell.grid_far m.step (by linarith only [m.step]) m.fine

theorem compare (m : Panel M x Ω u a E T D f) (n : Panel M x Ω u b E T L g)
    (ha : a ≤ 2*b) (hb : b ≤ 2*a) (hl : Length E C) (hr : 0 ≤ r)
    (hc : Rate M x Ω (envelope u) E T a b r)
    {l : Finset (Finset (ι ⊕ κ)) → ℝ}
    (t : Restricted (algebra M (envelope u) (Sum.elim D L)) x Ω
      (Cell.apart (tile (envelope u) (Sum.elim D L)) (distance a b))
      (index (envelope u) (Sum.elim D L) T) l)
    (hi : Ignores (index (envelope u) (Sum.elim D L) T) l) :
    |read u a E D f - read u b E L g| * min a b ≤ C * Boundary.multiplier 40 40 * r := by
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
    hd.opened _ (fun _ hj => hd.mem (Cell.anchor_mem (mem_live.mp (alive hj)))) hk hk' hi hr hp' hq' ?_
  have hd' := Restricted.transfer d m.belt m.disk m.tested t m.support hi m.far (d.apart hm)
  have he' := Restricted.transfer e n.belt n.disk n.tested t n.support hi n.far (e.apart hn)
  unfold read
  rw [hd',he']
  change 2 * (edge (P.energy l) _ / 2 - edge (Q.energy l) _ / 2) =
    edge (Q.project (P.energy l)) (index V W E) - edge (P.project (Q.energy l)) (index V W E)
  conv_rhs => rw [← Pi.sub_apply,← edge_sub,← P.compare Q,edge_sub,Pi.sub_apply]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Window
end
