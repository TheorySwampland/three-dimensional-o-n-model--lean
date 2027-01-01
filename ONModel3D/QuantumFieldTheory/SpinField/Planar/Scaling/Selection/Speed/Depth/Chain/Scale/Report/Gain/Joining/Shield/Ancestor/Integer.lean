module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Ancestor.Scene
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Pixel
import Mathlib.Tactic.Linarith

/-! Charge each occupied integral grid cell, independently of whether
its actual ancestor is present in the working forest. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

namespace Physical.Ancestor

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


open Shield.Lattice (axis axis_dist lattice_gap size_ratio locate)
open Stress.Fixed.Construction.Mesh.Root.Block (index)

def names (L : Experiment.Layout m) (ℓ h : ℕ) (S : Finset L.Index) :=
  S.biUnion fun x => (Icc (L.level x) h).image fun l =>
    (l,index 0 (Experiment.Layout.radius m ℓ l) (L.position ℓ x))

def integer (m ℓ N : ℕ) (hm : 0 < m) : Archive (ℕ × Site) where
  center a := Shield.Lattice.axis (size m ℓ N a.1) a.2
  side a := size m ℓ N a.1
  positive _ := size_pos ..
  distinct := by
    rintro ⟨i,x⟩ ⟨j,y⟩ t hi hj hd he
    dsimp only at hi hj hd he
    rcases lt_trichotomy i j with h|h|h
    · linarith only [(abs_le.mp he).1,size_ratio (ℓ := ℓ) (N := N) hm h,hi,size_pos m ℓ N i]
    · subst j
      rw [axis_dist (size_pos ..)] at hd
      by_cases hh : x = y
      · rw [hh]
      have hu := mul_le_mul_of_nonneg_left (lattice_gap hh) (size_pos m ℓ N i).le
      linarith only [hu,hd,hi,size_pos m ℓ N i]
    linarith only [(abs_le.mp he).2,size_ratio (ℓ := ℓ) (N := N) hm h,hj,size_pos m ℓ N j]

variable {M : Layout (Query L n ℓ N v R o)} {hr : r₀ ≤ R} {ho : g.Order mask M}
    {E : Epoch L (g.dossier d mask) M N k d}
    {ha : (I : Set (Query L n ℓ N v R o)).Pairwise M.apart}

theorem integer_bound (hp : Packed F₀ v s₀ I b (Scene.dueAt n R m₀)) :
    (names L ℓ (min N (N+1-b)) ((frames (g.room d ho hr) E).slice I ha).bottom).card ≤
      factor n m R m₀ d * I.card := by
  refine ancestor_count g C mask hp (D := integer m ℓ N g.positive)
    (r := g.room d ho hr) (E := E) (ha := ha) ?_
  intro y hy
  obtain ⟨x,hx,hh⟩ := mem_biUnion.mp hy
  obtain ⟨l,hl,rfl⟩ := mem_image.mp hh
  refine ⟨x,hx,l,(mem_Icc.mp hl).1,(mem_Icc.mp hl).2,rfl,?_⟩
  change dist (point L ℓ N x)
    (Shield.Lattice.axis (size m ℓ N l) (index 0 (Experiment.Layout.radius m ℓ l) (L.position ℓ x))) ≤ size m ℓ N l
  rw [← Shield.Lattice.point_eq]
  exact (locate (L.position ℓ x) l).le.trans (half_le_self (size_pos ..).le)

end Physical.Ancestor

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
