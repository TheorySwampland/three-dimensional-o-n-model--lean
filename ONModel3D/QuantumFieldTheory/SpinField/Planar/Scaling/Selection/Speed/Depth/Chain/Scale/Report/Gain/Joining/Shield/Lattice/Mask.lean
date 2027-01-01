module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Request
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Layer.Trim
import Mathlib.Tactic.Linarith

/-! Run selected grades first at each stage. In a top-level cell,
every disclosure of its visible prefix precedes the first
unselected grade at every other cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice

open Finset StatisticalMechanics
open Experiment (Layout)
open Layer (Issue)
open Layer.Issue (source)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped Classical

variable {m n ℓ N R : ℕ} {L : Layout m}
    {i j : L.Index} {a b : ℕ}

open Stress.Fixed.Gap.Screen.Grid (mem_move_box)
open Stress.Fixed.Construction.Mesh.Root.Block (tile index index_mem mem_tile center)
open Frontier.Letter.Physical (daughter Descends mem_below)
open Layer (Below)
variable {x y z : Site} {r : ℝ} {o : Space}
    {d : ℕ} {t : ↥L.nodes}

open Layer (Sensor Spot Pixel)
variable {σ : Sensor L} {v : ℕ} {p : Issue L n}

open Layer.Sensor (pins children)
open Layer (Room)
open Layer.Spot (Fits)

variable {B U : Type} {b₀ : U → B}
    {s : List (History.Stage (Recovery.Letter.Word B m × U))}
    {mask : Issue L s.length → Prop}
    {u w : Query L s.length ℓ N v R o}
    {r₀ k m₀ : ℕ} {α δ β : ℝ}
    {D : Frontier.Layout (Query L s.length ℓ N v R o)}

namespace Scene

open March (Zone Inside Legal Closed)
open Layer (Position Station)
open Layer.Spot (panel station)

variable {g : Scene L ℓ N v R o σ}
    {Z : Zone (g.mesh mask).balls} {hs : Sweep.State (Query L s.length ℓ N v R o)}
    {l : ℝ} {c : L.Index → Space}

open Layer (Target Mask selectedPrefix)
open Frontier.Letter.Physical (extract)
open Raw (Evidence)
variable {h e : ℕ} {Q : Ports (L.State B U)}
    {E Y C : Type} {f : L.State B U → Y} {k₀ : Y → E} {f₀ : L.State B U → C}
    {τ : Target L b₀ s h (Trace.window v z) Q}
    {tag : Mask n}

def marked (tag : Mask n) : Issue L n → Prop
  | .inl _ => False
  | .inr (_,none) => True
  | .inr (z,some j) => tag.shows z.val.2 j

def seek (tag : Mask n) (u : Query L n ℓ N v R o) : Prop :=
  ¬ (L.level (source u.val) = N ∧ marked tag u.val)

theorem marked_before {w : ↥L.nodes} {k : Fin n}
    (ht : 0 < L.level (source p)) (hk : tag.shows w.val.2 k) (hp : ¬ marked tag p) :
    rankOf R (marked tag) (.inr (w,some k)) < rankOf R (marked tag) p := by
  by_cases hs : k.val+1 ≤ serial p
  · have hx : marked tag (.inr (w,some k)) := hk
    apply order
    rw [priority,priority,ite_eq_left hx,ite_eq_right hp]
    change 2*(k.val+1)+0 < _
    omega
  obtain ⟨j,hj,he⟩ := hk
  have hh : k ≤ j := he.elim le_of_lt (fun h => h.1.le)
  rcases p with p|⟨z,_|i⟩
  · exact (lt_irrefl 0 ht).elim
  · exact (hp trivial).elim
  exact (hp ⟨j,hj,.inl (lt_of_lt_of_le (show i < k by
    change ¬ k.val+1 ≤ i.val+1 at hs
    exact Fin.lt_def.mpr (by omega)) hh)⟩).elim

theorem marked_adds {j : Site} (hj : j ∈ Trace.window v z \ Trace.window e z)
    (ht : Q.Test (Trace.window e z) (Trace.window v z) f f₀ k₀)
    {r : Option (Fin s.length)}
    (hp : marked τ.mask (.inr (τ.top j (mem_sdiff.mp hj).1,r))) :
    (Issue.one σ b₀ s (.inr (τ.top j (mem_sdiff.mp hj).1,r))).Adds (.record (k₀ ∘ f)) := by
  cases r with
  | none => exact ⟨Subset.rfl,fun _ _ he =>
      (τ.visible _ _ _ (mem_sdiff.mp hj).1 (ht.visible _ _ he j hj)).1⟩
  | some k => exact ⟨Subset.rfl,fun _ _ he =>
      (τ.visible _ _ _ (mem_sdiff.mp hj).1 (ht.visible _ _ he j hj)).2 k hp⟩

theorem in_window (h : L.level i = N) :
    L.slot i ∈ Trace.window v z ↔ dist (axis 1 z) (point L ℓ N i) ≤ v := by
  rw [Trace.window,mem_move_box,point,h,size_self,axis_dist zero_lt_one,one_mul,dist_comm]

theorem top_slot (τ : Target L b₀ s h (Trace.window v z) Q)
    (hi : L.level i = h+1) (hj : L.slot i ∈ Trace.window v z) :
    i = .inr (τ.top (L.slot i) hj) := L.slot_unique hi rfl

theorem sized (hu : allowed L ℓ N v R (axis 1 z) i) (hi : L.level i = N) :
    L.slot i ∈ Trace.window v z := by
  apply (in_window (ℓ := ℓ) hi).mpr
  simpa only [scope,hi,size_self,sub_self,mul_zero,add_zero] using hu.2

end Scene

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end
