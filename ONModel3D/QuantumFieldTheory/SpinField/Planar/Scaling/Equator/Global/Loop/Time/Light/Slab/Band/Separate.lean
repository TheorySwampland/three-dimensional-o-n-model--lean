module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Band.Marker.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Plate.Transverse.Site
import Mathlib.Tactic.FinCases

/-! # Separation of the reflected band regions in a periodic section -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Band

open UniqueCFT.Entropy
open Word (incidentSites)
open Equator.Plane (Bit)

private theorem bit (r : ZMod 2) : r = 0 ∨ r = 1 :=
  (by decide : ∀ r : ZMod 2, r = 0 ∨ r = 1) r

private theorem cell_window {L R : ℕ} (hR : 2 ≤ R) (hL : 64*R ≤ L)
    (r : ZMod 2) {x c u : ℤ} (hc : (L:ℤ) ≤ c ∧ c ≤ 2*L)
    (hx : 8*|x-c| ≤ (L:ℤ)) (hu : |u| ≤ (R:ℤ)) :
    (if r = 0 then 0 else 4*(L:ℤ)) ≤ markerCoordinate L r x+u ∧
      markerCoordinate L r x+u < (if r = 0 then 4*(L:ℤ) else 8*(L:ℤ)) := by
  have hlow := neg_le_abs (x-c)
  have hhigh := le_abs_self (x-c)
  obtain ⟨hu₁,hu₂⟩ := abs_le.mp hu
  by_cases hr : r = 0 <;> simp only [markerCoordinate,hr,ite_true,ite_false] <;> omega

private theorem coordinate {L R : ℕ} (hR : 2 ≤ R) (hL : 64*R ≤ L)
    (r q : ZMod 2) {x y c u v : ℤ} (hc : (L:ℤ) ≤ c ∧ c ≤ 2*L)
    (hx : 8*|x-c| ≤ (L:ℤ)) (hy : 8*|y-c| ≤ (L:ℤ))
    (hu : |u| ≤ (R:ℤ)) (hv : |v| ≤ (R:ℤ))
    (he : ((markerCoordinate L r x+u : ℤ) : ZMod (8*L)) =
      ((markerCoordinate L q y+v : ℤ) : ZMod (8*L))) :
    markerCoordinate L r x+u = markerCoordinate L q y+v ∧ r = q := by
  have h₁ := cell_window hR hL r hc hx hu
  have h₂ := cell_window hR hL q hc hy hv
  have hbound (r : ZMod 2) (z : ℤ)
      (hz : (if r = 0 then 0 else 4*(L:ℤ)) ≤ z ∧
        z < (if r = 0 then 4*(L:ℤ) else 8*(L:ℤ))) :
      0 ≤ z ∧ z < (8*L:ℕ) := by
    by_cases hr : r = 0 <;> simp only [hr,ite_true,ite_false] at hz <;> omega
  have hx' := hbound r _ h₁
  have hy' := hbound q _ h₂
  have e := (ZMod.intCast_eq_intCast_iff' _ _ _).mp he
  rw [Int.emod_eq_of_lt hx'.1 hx'.2, Int.emod_eq_of_lt hy'.1 hy'.2] at e
  refine ⟨e, ?_⟩
  rcases bit r with rfl | rfl <;> rcases bit q with rfl | rfl <;>
    simp at h₁ h₂ ⊢ <;> omega

variable {s t : Finset Bit} {j : Fin 2} {L R : ℕ} {a : Sweep.Site}

private theorem Facing.near (hp : Facing j L R a s t) {c : Bool} {z : Sweep.Site}
    (hz : z ∈ if c then incidentSites t else incidentSites s) (i : Fin 2) :
    8 * |z i + a i - (if i = j then 2*(L:ℤ) else L)| ≤ L := by
  have hmem : z ∈ incidentSites s ∪ incidentSites t := by
    cases c
    · exact Finset.mem_union_left _ hz
    · exact Finset.mem_union_right _ hz
  rcases hp with hp | hp
  · exact hp.near z hmem i
  · exact hp.near z (by rwa [Finset.union_comm]) i

private theorem Facing.gap (hp : Facing j L R a s t) {z w : Sweep.Site}
    (hz : z ∈ incidentSites s) (hw : w ∈ incidentSites t) :
    8*(R:ℤ) ≤ |(z j+a j)-(w j+a j)| := by
  rcases hp with hp | hp
  · have h := neg_le_abs ((z j+a j)-(w j+a j))
    have hz := hp.left z hz
    have hw := hp.right w hw
    omega
  · have h := le_abs_self ((z j+a j)-(w j+a j))
    have hw := hp.left w hw
    have hz := hp.right z hz
    omega

/-- Equal periodic coordinates recover the two spatial cell labels and the
band label even after independent bounded translations. -/
theorem Facing.spatial (hp : Facing j L R a s t) (hR : 2 ≤ R) (hL : 64*R ≤ L)
    {c d : Bool} {z w : Sweep.Site}
    (hz : z ∈ if c then incidentSites t else incidentSites s)
    (hw : w ∈ if d then incidentSites t else incidentSites s)
    (r q : Fin 2 → ZMod 2) (u v : Sweep.Site)
    (hu : ∀ i, |u i| ≤ (R:ℤ)) (hv : ∀ i, |v i| ≤ (R:ℤ))
    (he : ∀ i, ((markerCoordinate L (r i) (z i+a i)+u i : ℤ) : ZMod (8*L)) =
      ((markerCoordinate L (q i) (w i+a i)+v i : ℤ) : ZMod (8*L))) :
    (∀ i, markerCoordinate L (r i) (z i+a i)+u i = markerCoordinate L (q i) (w i+a i)+v i) ∧
      r = q ∧ c = d := by
  have hcoord (i : Fin 2) :=
    coordinate hR hL (r i) (q i)
      (show (L:ℤ) ≤ (if i = j then 2*(L:ℤ) else L) ∧
          (if i = j then 2*(L:ℤ) else L) ≤ 2*L by split <;> omega)
      (hp.near hz i) (hp.near hw i) (hu i) (hv i) (he i)
  have hrq : r = q := funext fun i => (hcoord i).2
  refine ⟨fun i => (hcoord i).1, hrq, ?_⟩
  have hj := (hcoord j).1
  rw [← hrq] at hj
  have hnear : |(z j+a j)-(w j+a j)| ≤ 2*(R:ℤ) := by
    obtain ⟨hu₁,hu₂⟩ := abs_le.mp (hu j)
    obtain ⟨hv₁,hv₂⟩ := abs_le.mp (hv j)
    simp only [markerCoordinate] at hj
    split at hj <;> rw [abs_le] <;> omega
  cases c <;> cases d
  · rfl
  · have h := hp.gap hz hw
    omega
  · have h := hp.gap hw hz
    rw [abs_sub_comm] at h
    omega
  · rfl

/-- A family of reflected events reduces injectively, with disjoint images
at any common time once its time cell is determined. -/
theorem Facing.sections (hp : Facing j L R a s t) (hR : 2 ≤ R) (hL : 64*R ≤ L)
    {n : ℕ} (T : ℕ+) (hT : T.val = 8*L) (E : Chess.Slot × Bool → Plate.Event n)
    (u : Chess.Slot × Bool → Sweep.Site)
    (hu : ∀ i k, |u i k| ≤ (R:ℤ))
    (hregion : ∀ i, (E i).probe.region ⊆ if i.2 then incidentSites t else incidentSites s)
    (hpose : ∀ i z k, (E i).pose.atSite z k =
      markerCoordinate L (if k = 0 then i.1.1 else i.1.2.1) (z k+a k)+u i k)
    (htime : ∀ i i', ((E i).time : ZMod T.val) = ((E i').time : ZMod T.val) →
      i.1.2.2 = i'.1.2.2) :
    (∀ i, Set.InjOn ((E i).pose.reduce T T) ↑(E i).probe.region) ∧
      ∀ i i', i ≠ i' → ((E i).time : ZMod T.val) = ((E i').time : ZMod T.val) →
        Disjoint ((E i).probe.region.image ((E i).pose.reduce T T))
          ((E i').probe.region.image ((E i').pose.reduce T T)) := by
  let r (i : Chess.Slot × Bool) (k : Fin 2) := if k = 0 then i.1.1 else i.1.2.1
  have cast_eq (i i' : Chess.Slot × Bool) (z w : Sweep.Site)
      (e : (E i).pose.reduce T T z = (E i').pose.reduce T T w) (k : Fin 2) :
      ((markerCoordinate L (r i k) (z k+a k)+u i k : ℤ) : ZMod (8*L)) =
        ((markerCoordinate L (r i' k) (w k+a k)+u i' k : ℤ) : ZMod (8*L)) := by
    rw [← hT]
    change ((markerCoordinate L (if k = 0 then i.1.1 else i.1.2.1) (z k+a k)+u i k : ℤ) : ZMod T.val) =
      ((markerCoordinate L (if k = 0 then i'.1.1 else i'.1.2.1) (w k+a k)+u i' k : ℤ) : ZMod T.val)
    rw [← hpose i z k, ← hpose i' w k]
    simp only [Plate.Pose.reduce_apply] at e
    fin_cases k
    · exact congrArg Prod.fst e
    · exact congrArg Prod.snd e
  have recover (i i' : Chess.Slot × Bool) (z w : Sweep.Site)
      (hz : z ∈ (E i).probe.region) (hw : w ∈ (E i').probe.region)
      (e : (E i).pose.reduce T T z = (E i').pose.reduce T T w) :
      (E i).pose.atSite z = (E i').pose.atSite w ∧ r i = r i' ∧ i.2 = i'.2 := by
    obtain ⟨h, hr, hc⟩ := hp.spatial hR hL (hregion i hz) (hregion i' hw)
      (r i) (r i') (u i) (u i') (hu i) (hu i') (cast_eq i i' z w e)
    refine ⟨funext fun k => ?_, hr, hc⟩
    rw [hpose, hpose]
    exact h k
  refine ⟨?_, ?_⟩
  · intro i z hz w hw e
    exact (E i).pose.atSite_injective (recover i i z w hz hw e).1
  · intro i i' hi ht
    refine Finset.disjoint_left.mpr fun _ h₁ h₂ => ?_
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨w,hw,he⟩ := Finset.mem_image.mp h₂
    obtain ⟨_,hr,hc⟩ := recover i i' z w hz hw he.symm
    exact hi (Prod.ext
      (Prod.ext (congrFun hr 0) (Prod.ext (congrFun hr 1) (htime i i' ht))) hc)

/-- Exchanging the transverse axes preserves section injectivity and
disjointness at each periodic time. -/
theorem sections_swap {I : Type*} {n : ℕ} {T : ℕ+} (E : I → Plate.Event n)
    (hinj : ∀ i, Set.InjOn ((E i).pose.reduce T T) ↑(E i).probe.region)
    (hsep : ∀ i i', i ≠ i' → ((E i).time : ZMod T.val) = ((E i').time : ZMod T.val) →
      Disjoint ((E i).probe.region.image ((E i).pose.reduce T T))
        ((E i').probe.region.image ((E i').pose.reduce T T))) :
    let S := fun i => (E i).swap
    (∀ i, Set.InjOn ((S i).pose.reduce T T) ↑(S i).probe.region) ∧
      ∀ i i', i ≠ i' → ((S i).time : ZMod T.val) = ((S i').time : ZMod T.val) →
        Disjoint ((S i).probe.region.image ((S i).pose.reduce T T))
          ((S i').probe.region.image ((S i').pose.reduce T T)) := by
  let S := fun i => (E i).swap
  have swap_reduce (i : I) (z : Sweep.Site) :
      (S i).pose.reduce T T z = ((E i).pose.reduce T T z).swap := by
    simp [S, Plate.Event.swap, Plate.Pose.reduce_apply, Plate.Pose.atSite_swap]
  have recover {i i' : I} {z w : Sweep.Site}
      (h : (S i).pose.reduce T T z = (S i').pose.reduce T T w) :
      (E i).pose.reduce T T z = (E i').pose.reduce T T w := by
    rw [swap_reduce, swap_reduce] at h
    exact Prod.swap_injective h
  refine ⟨?_, ?_⟩
  · intro i z hz w hw he
    exact hinj i hz hw (recover he)
  · intro i i' hi ht
    refine Finset.disjoint_left.mpr fun _ h₁ h₂ => ?_
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h₁
    obtain ⟨w,hw,he⟩ := Finset.mem_image.mp h₂
    exact Finset.disjoint_left.mp (hsep i i' hi ht)
      (Finset.mem_image_of_mem _ hz) (Finset.mem_image.mpr ⟨w, hw, recover he⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Band
end
