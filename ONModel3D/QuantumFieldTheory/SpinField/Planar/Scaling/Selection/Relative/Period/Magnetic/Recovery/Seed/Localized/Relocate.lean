module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Outlet
import Mathlib.Tactic.Linarith

/-! A distinguished input can be moved to every point of the closed unit ball while keeping all of its branch relations. At the boundary its protection radius is chosen after the old family. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized

open Network Network.Flow Network.Flow.Mark
open Speed.Depth.Radial.Magnetic.Word
open Critical (Spacing)
open QFTInfra.Foundation (Point radius)
open Filter Finset
open scoped Topology Classical

variable {A B : ℝ} {w : Family} {t u : Leg}

def Admits (A B : ℝ) (i : Item) (u : Leg) : Prop :=
  Free A B (.inl u) i ∧ (Within A B (.inl u) i ↔ Tree.Surround A i)

theorem admits_near (ha : 1 ≤ A) (hb : 1 ≤ B) {i : Item} (hc : Tree.Clear A B i)
    (ht : Tree.Near A B (.inl t)) : Admits A B i t := by
  refine ⟨(hc.free ht).symm,fun he => ?_,fun h => Tree.surround h ht⟩
  exact hc.resolve_left fun h => Tree.exclusion ha hb (i := .inl t) (j := i)
    (by rw [Apart,add_comm,radius_flip]; exact Tree.avoid h ht) he

theorem admit_small (ha : 1 ≤ A) (hb : 1 ≤ B) {i : Item} (hc : Tree.Clear A B i)
    {x : Point 2} (hx : radius x ≤ 1) :
    ∀ᶠ r : ℝ in 𝓝 0, ∀ hr : 0 < r, Admits A B i (x,⟨r,hr⟩,0) := by
  rcases hc with h|h
  · have ht := Diagram.radius_triangle i.center x 0
    rw [sub_zero,sub_zero,Diagram.radius_distance_comm i.center x] at ht
    have ht₀ : 0 < radius (x-i.center) - A * i.last B := by linarith only [hx,h,ht]
    have he := (continuous_const.mul continuous_id : Continuous fun r : ℝ => A*r).tendsto 0
    simp only [Pi.mul_apply,mul_zero] at he
    filter_upwards [he.eventually (gt_mem_nhds ht₀)] with r hr h₀
    have hh : Apart A B (.inl (x,⟨r,h₀⟩,0)) i := lt_sub_iff_add_lt.mp hr
    refine ⟨Or.inl hh,fun k => (Tree.exclusion ha hb hh k).elim,fun k => ?_⟩
    unfold Tree.Surround at k
    exfalso
    linarith only [k,h,Tree.hole_bound ha hb i]
  have ht := Diagram.radius_triangle x 0 i.center
  rw [sub_zero,zero_sub] at ht
  have hn : radius (-i.center) = radius i.center := by
    simpa using radius_flip 0 i.center
  unfold Tree.Surround at h
  have ht₀ : 0 < i.hole A - radius (x-i.center) := by linarith only [hx,h,ht,hn]
  have he := (continuous_const.mul continuous_id : Continuous fun r : ℝ => A*r).tendsto 0
  simp only [Pi.mul_apply,mul_zero] at he
  filter_upwards [he.eventually (gt_mem_nhds ht₀)] with r hr h₀
  have hh : Within A B (.inl (x,⟨r,h₀⟩,0)) i := lt_sub_iff_add_lt'.mp hr
  exact ⟨Or.inr (Or.inl hh),fun _ => h,fun _ => hh⟩

def ClearAt (A B : ℝ) (w : Family) (t : Leg) : Prop :=
  ∀ i ∈ Tree.nodes w, i ≠ .inl t → Tree.Clear A B i

def Accepts (A B : ℝ) (w : Family) (t u : Leg) : Prop :=
  ∀ i ∈ Tree.nodes w, i ≠ .inl t → Admits A B i u

theorem acceptable (ha : 1 ≤ A) (hb : 1 ≤ B) (hc : ClearAt A B w t)
    {x : Point 2} (hx : radius x ≤ 1) :
    ∃ u : Leg, u.1 = x ∧ Accepts A B w t u := by
  have he : ∀ᶠ r : ℝ in 𝓝 0, ∀ j : Fin w.1, w.2 j ≠ .inl t →
      ∀ hr : 0 < r, Admits A B (w.2 j) (x,⟨r,hr⟩,0) := by
    refine eventually_all.mpr fun j => ?_
    by_cases hj : w.2 j = .inl t
    · exact .of_forall fun _ h => (h hj).elim
    exact (admit_small ha hb (hc _ (Tree.mem_nodes.mpr ⟨j,rfl⟩) hj) hx).mono fun _ h _ => h
  have hp : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  obtain ⟨r,hr,h⟩ := (hp.and
    (he.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨(x,⟨r,hr⟩,0),rfl,fun i hi hn => ?_⟩
  obtain ⟨j,rfl⟩ := Tree.mem_nodes.mp hi
  exact h j hn hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized
end
