module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Ledger
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Row
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The stopping letters of a request have diameter bounded by its
physical horizon. They remain within a fixed tolerance of the walk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom

open Finset
open scoped Classical

open Frontier.Letter.Physical
open Frontier.Letter.Physical.Ancestor

open Shield.Lattice (Space Archive Folder size size_pos size_strict size_later directory point
  Scene Query Choice folder ranks span capAt cap_home epoch)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Layer (Room Spot ScaleMap Issue)
open Layer.Issue (source)

variable {Y : Type} [DecidableEq Y] {m ℓ n d N k b r₀ R v m₀ a : ℕ}
    {α δ β c ε γ : ℝ} {o : Space}
    {L : Experiment.Layout m} {σ : Layer.Sensor L}
    (g : Scene L ℓ N v R o σ) (C : Choice R (ranks n R) m₀ α δ β)
    (mask : Issue L n → Prop) {I : Finset (Query L n ℓ N v R o)}
    {D : Archive Y} {V : Finset Y}

local notation "F₀" => folder C (Scene.positive g) (Scene.raised g) mask
local notation "M₀" => Scene.planAt g C mask k d
local notation "G₀" => Scene.mesh g mask
local notation "s₀" => span R (ranks n R) m₀



variable {S : Finset L.Index}
local notation "B₀" => min N (N+1-b)

def Stops (S : Finset L.Index) (I : Finset (Query L n ℓ N v R o)) :=
  ∀ x ∈ S, ∃ i ∈ I, L.level x ≤ L.level (source i.val) ∧
    dist ((G₀).center i) (point L ℓ N x) ≤ 2*(G₀).width i

variable {M : Frontier.Layout (Query L n ℓ N v R o)} {hr : r₀ ≤ R} {ho : g.Order mask M}
    {E : Epoch L (g.dossier d mask) M N k d}
    {ha : (I : Set (Query L n ℓ N v R o)).Pairwise M.apart}

theorem stops : Stops g mask ((frames (g.room d ho hr) E).slice I ha).bottom I := by
  intro x hx
  obtain ⟨i,hi,hh⟩ := mem_biUnion.mp hx
  obtain ⟨ht,he⟩ := mem_filter.mp hh
  change L.level x = L.level (source i.val)-d at he
  exact ⟨i,hi,by omega,(g.room d ho hr).tree i x ht⟩

theorem below (hp : Packed F₀ v s₀ I b (Scene.dueAt n R m₀)) (hs : Stops g mask S I) :
    ∀ x ∈ S, L.level x ≤ B₀ := by
  intro x hx
  obtain ⟨i,hi,hx,_⟩ := hs x hx
  have hu := hp.1 i hi
  change b ≤ N+1-L.level (source i.val) at hu
  have := i.property.1
  omega

theorem diameter (hp : Packed F₀ v s₀ I b (Scene.dueAt n R m₀)) (hs : Stops g mask S I) :
    ∀ x ∈ S, ∀ y ∈ S, dist (point L ℓ N x) (point L ℓ N y) ≤
      (if b = 0 then 6*(v:ℝ) else 4*(R:ℝ))*size m ℓ N B₀ := by
  intro x hx y hy
  obtain ⟨i,hi,_,hx⟩ := hs x hx
  obtain ⟨j,hj,_,hy⟩ := hs y hy
  have hu := hp.2.2.1 i hi j hj
  have ht : dist (point L ℓ N x) (point L ℓ N y) ≤
      2*(dist ((G₀).center i) ((G₀).center j) + (G₀).width i + (G₀).width j) := by
    rw [dist_comm] at hx
    linarith only [hx,hy,dist_triangle (point L ℓ N x) ((G₀).center i) (point L ℓ N y),
      dist_triangle ((G₀).center i) ((G₀).center j) (point L ℓ N y),
      show 0 ≤ dist ((G₀).center i) ((G₀).center j) from dist_nonneg]
  refine ht.trans ((mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_)
  by_cases he : b = 0
  · rw [ite_eq_left he,ite_eq_left he,he,Nat.sub_zero,min_eq_left (Nat.le_succ _),Shield.Lattice.size_self]
    ring
  rw [ite_eq_right he,ite_eq_right he]
  change 2*(2*(R:ℝ)*_) = _
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom
end
