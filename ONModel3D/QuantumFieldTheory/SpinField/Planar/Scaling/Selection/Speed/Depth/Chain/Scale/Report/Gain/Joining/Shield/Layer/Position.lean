module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Guard
import Mathlib.Tactic.Linarith

/-! Take the inside of the final interface on both the raw spins and
the private cells. The wall has width measured in units of each
individual task, so deeper initial levels use the same cut. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer

open Finset
open Frontier (Ordered)
open Raw (Draw Evidence)
open Raw.Exchange (splice patch Rows)
open scoped Classical ENNReal

variable {I : Type} {A : I → Type} {Λ S : Finset Site} {R : Finset I}
    {i j : I} {x y z : Draw Λ (∀ i, A i)}

open Raw (Panel Pair)
open Raw.Exchange (Aligned splice Fits Carries block)
open Sweep (State Status)
open March (mark Active Zone Closed)
open Shield.Tree (Balls)

variable {T E : Type}  [MetricSpace E] {B : Board Λ A}
    {G : Balls T E} {Z : Zone G} {s : State T} {P : Panel T (∀ i, A i)}
    {D F : Evidence (∀ i, A i)} {a b u v : Draw Λ (∀ i, A i)}
    {J : T → Draw Λ (∀ i, A i) → ℝ}

open March (Inside Legal active_on_cut)
open StatisticalMechanics
variable {N : Station B P} {r : ℝ}

structure Position (N : Station B P) (Z : Zone G) where
  cell : I → E
  spin : Site → E
  bound : ∀ t, Z.use t → cell (N.source t) = G.center t
  pins : ∀ t, Z.use t → ∀ v : Status, ∀ i ∈ (P.item t v).pins,
    dist (G.center t) (spin i) ≤ G.radius t/3
  bulk : ∀ t, Z.use t → ∀ u v : (∀ i, A i),
    (∀ i, dist (G.center t) (cell i) ≤ G.radius t/3 → u i = v i) →
    (P.all t).code u v
  margin : ∀ S : Finset Site, S ⊆ Λ → (∀ i ∈ S, dist Z.z (spin i) < Z.outer) →
    neighborhood S ⊆ Λ
  terminal : ∀ S : Finset Site, S ⊆ Λ → (∀ i ∈ S, dist Z.z (spin i) < Z.outer) →
    ∀ j ∈ neighborhood S, j ∉ S → ∃ i ∈ S, ∃ t, Z.use t ∧ j ∈ (P.one t).pins ∧
      dist (G.center t) (spin i) ≤ G.radius t/30 ∧ dist (G.center t) (spin j) ≤ G.radius t/30

namespace Position

variable (M : Position N Z)

def raw (s : State T) := Λ.filter fun i => Inside Z s (M.spin i)

theorem spin_mem {i : Site} (hi : i ∈ Λ) :
    i ∈ M.raw s ↔ Inside Z s (M.spin i) := by simp [raw,hi]

theorem outside {t : T} (ht : mark s t) {p : E}
    (hd : dist (G.center t) p ≤ G.radius t/3) : ¬ Inside Z s p :=
  fun h => by linarith only [h.2 t ht,hd,G.positive t]

theorem wall (hl : Legal Z r s) : Wall P Z s (M.raw s) Λ := by
  have hx : M.raw s ⊆ Λ := filter_subset _ _
  have ho : ∀ i ∈ M.raw s, dist Z.z (M.spin i) < Z.outer :=
    fun _ hi => (mem_filter.mp hi).2.1
  have h := M.margin _ hx ho
  refine ⟨h,?_,?_⟩
  · intro j hj hn
    obtain ⟨i,hi,t,hu,hp,hd,he⟩ := M.terminal _ hx ho j hj hn
    exact ⟨t,active_on_cut hu (mem_filter.mp hi).2
      (mt (M.spin_mem (h hj)).mpr hn) hd he,hp⟩
  intro t ht
  refine disjoint_left.mpr fun i hi hp => ?_
  exact outside ht (M.pins t (hl.used _ ht.done) _ i hp) (mem_filter.mp hi).2

variable [Fintype I]

def atoms (s : State T) := univ.filter fun i => Inside Z s (M.cell i)

theorem cell_mem : i ∈ M.atoms s ↔ Inside Z s (M.cell i) := by simp [atoms]

theorem guard (hl : Legal Z r s) : Guard N s (M.atoms s) := by
  constructor
  · intro t ht hi
    have hm : mark s t := .inl ht
    apply outside hm _ (M.cell_mem.mp hi)
    rw [M.bound t (hl.used t hm.done),dist_self]
    exact div_nonneg (G.positive t).le (by norm_num)
  intro t ht u v
  have hm : mark s t := .inr ht
  refine M.bulk t (hl.used _ hm.done) _ _ (fun i hi => ?_)
  have hn : i ∉ M.atoms s := mt M.cell_mem.mp (outside hm hi)
  exact (ite_eq_right hn).symm

end Position

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer
end
