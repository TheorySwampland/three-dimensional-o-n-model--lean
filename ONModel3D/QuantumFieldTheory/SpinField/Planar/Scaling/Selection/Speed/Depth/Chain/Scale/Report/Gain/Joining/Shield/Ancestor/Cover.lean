module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Ancestor.Bundle
import Mathlib.Tactic.Linarith

/-! Pay for any actual ancestor cover. Fine cells are charged
directly to a stop. Coarser cells use the archived level of an
original task, even when the geometric ancestor itself is absent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

namespace Physical.Ancestor

open Shield.Lattice (Mesh Space Archive Folder size size_pos size_strict size_later directory point)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Layer (Room Spot ScaleMap)
open Layer.Issue (source)

variable {T U Y : Type} [Fintype U] [DecidableEq U] [DecidableEq Y]
    {R c p a : ℝ} {K m ℓ n d N k b r₀ : ℕ}
    {G : Shield.Lattice.Mesh T R K} {A : Archive U} {D : Archive Y}
    {F : Folder G A p a} {S I : Finset T} {V : Finset Y}
    {M : Layout T} {L : Experiment.Layout m} {q : T → Spot L n}
    {π₀ : ScaleMap G c r₀} {g : Room q G π₀ M} {E : Epoch L q M N k d}
    {ha : (I : Set T).Pairwise M.apart}


def Covers (D : Archive Y) (V : Finset Y) (g : Room q G π₀ M)
    (E : Epoch L q M N k d) (ha : (I : Set T).Pairwise M.apart) (ℓ b : ℕ) :=
  ∀ y ∈ V, ∃ x ∈ ((frames g E).slice I ha).bottom, ∃ l,
    L.level x ≤ l ∧ l ≤ min N (N+1-b) ∧ D.side y = size m ℓ N l ∧
      dist (g.cell x) (D.center y) ≤ D.side y

def Raised (A : Archive U) (G : Shield.Lattice.Mesh T R K) (q : T → Spot L n) (ℓ N : ℕ) :=
  ∀ i l, L.level (source (q i).home) ≤ l → l ≤ N →
    ∃ u, A.side u = size m ℓ N l ∧ dist (G.center i) (A.center u) ≤ A.side u

omit [DecidableEq Y] in
theorem charged (hc : Covers D V g E ha ℓ b)
    (hm : 0 < m) (hs : ∀ i, G.side i = size m ℓ N (L.level (source (q i).home)))
    (hh : size m ℓ N (min N (N+1-b)) ≤ F.height b)
    (hp : ∀ i, p * G.balls.radius i ≤ G.side i)
    (hu : Raised A G q ℓ N) : Charged F D m d b I V := by
  intro y hy
  obtain ⟨x,hx,l,hxl,hl,he,hd⟩ := hc y hy
  obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
  obtain ⟨hm₁,hm₂⟩ := mem_filter.mp hx
  change L.level x = L.level (source (q i).home)-d at hm₂
  have hv := (dist_triangle _ _ _).trans (add_le_add (g.tree i x hm₁) hd)
  by_cases hl' : l ≤ L.level (source (q i).home)
  · left
    refine ⟨i,hi,mem_filter.mpr ⟨hy,?_,?_,hv⟩⟩
    · rw [hs,he,← size_later]
      exact (size_strict hm).monotone (by omega)
    rw [hs,he]
    exact (size_strict hm).monotone hl'
  obtain ⟨u,hu₀,hu₁⟩ := hu i l (le_of_not_ge hl') (le_trans hl (min_le_left _ _))
  have hside : G.side i ≤ A.side u := by
    rw [hu₀,hs]
    exact (size_strict hm).monotone (le_of_not_ge hl')
  have hw : G.width i ≤ R*A.side u :=
    mul_le_mul_of_nonneg_left hside (zero_le_one.trans G.large)
  have hr : D.side y = A.side u := he.trans hu₀.symm
  right
  refine ⟨u,mem_biUnion.mpr ⟨i,hi,A.mem_stem.mpr
    ⟨(hp i).trans hside,?_,?_⟩⟩,mem_filter.mpr ⟨hy,hr,?_⟩⟩
  · rw [hu₀]
    exact ((size_strict hm).monotone hl).trans hh
  · exact hu₁.trans (le_add_of_nonneg_left (mul_nonneg (by norm_num) (G.balls.positive i).le))
  rw [dist_comm] at hu₁
  linarith only [hu₁,hv,hr,hw,dist_triangle (A.center u) (G.center i) (D.center y)]

end Physical.Ancestor

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
