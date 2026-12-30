module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Cut.Height
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Cut.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Sheet.Count
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Amplitude.Volume.Side
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A shell over any set in the time-zero plane. Together with the
plane the shell is covered by three graphs. It screens the set from
all spins beyond the prescribed distance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Cut

open Finset StatisticalMechanics UniqueCFT.Entropy
open Equator.Plane (place)
open Equator.Prior (flat)
open Equator.Prior.Sheet (Covered Graph)
open Turn (ensemble tilted)

variable {A : Finset Sweep.Site} (hA : A.Nonempty) {Λ J Y : Finset Site} {d : ℝ} {x : Site}

def surface (Λ : Finset Site) (d : ℝ) :=
  Λ.filter fun p => |height hA p - d/2| ≤ 1

theorem mem_surface : x ∈ surface hA Λ d ↔ x ∈ Λ ∧ |height hA x - d/2| ≤ 1 := mem_filter

theorem beside (hd : 8 ≤ d) (hx : x ∈ surface hA Λ d) :
    ∃ i ∈ A, dist x (place i) ≤ d := by
  obtain ⟨i,hi,h⟩ := nearest hA x
  exact ⟨i,hi,h.trans (by linarith only [hd,(abs_le.mp ((mem_surface hA).mp hx).2).2])⟩

theorem away (hd : 8 ≤ d) (hx : x ∈ surface hA Λ d) {i : Sweep.Site} (hi : i ∈ A) :
    d/8 ≤ dist (place i) x := by
  rw [dist_comm]
  linarith only [hd,(abs_le.mp ((mem_surface hA).mp hx).2).1,height_le hA x hi]

theorem beyond (hd : 8 ≤ d) (hx : x ∈ surface hA Λ d) {y : Site}
    (hy : ∀ i ∈ A, d ≤ dist (place i) y) : d/8 ≤ dist x y := by
  obtain ⟨i,hi,he⟩ := nearest hA x
  rw [dist_comm] at he
  linarith only [hd,(abs_le.mp ((mem_surface hA).mp hx).2).2,he,hy i hi,dist_triangle (place i) x y]

theorem covered (hJ : ∀ i ∈ J, i 0 = 0) : Covered 3 1 (J ∪ flat A ∪ surface hA Λ d) := by
  let f (u v : ℝ) := d/2 - horizontal hA u v
  have hf : ∀ u v s t, |f u v - f s t| ≤ 1*(|u-s| + |v-t|) := by
    intro u v s t
    have h := slope hA s t u v
    rw [abs_sub_comm s,abs_sub_comm t] at h
    unfold f
    exact abs_le.mpr ⟨by linarith only [slope hA u v s t],by linarith only [h]⟩
  have hg : ∀ u v s t, |-f u v - -f s t| ≤ 1*(|u-s| + |v-t|) := by
    intro u v s t
    rw [neg_sub_neg,abs_sub_comm]
    exact hf ..
  have hz : ∀ u v s t : ℝ, |(0:ℝ) - 0| ≤ 1*(|u-s| + |v-t|) := by
    intro u v s t
    simp only [sub_zero,abs_zero,one_mul]
    exact add_nonneg (abs_nonneg _) (abs_nonneg _)
  refine ⟨![Graph.upright (fun _ _ => 0) hz,Graph.upright f hf,
    Graph.upright (fun u v => -f u v) hg],fun x hx => ?_⟩
  rcases mem_union.mp hx with hp | hp
  · have h₀ : x 0 = 0 := (mem_union.mp hp).elim (hJ x) Equator.Prior.Volume.flat_time
    exact ⟨0,Graph.near_upright.mpr (by simp [h₀])⟩
  have h := ((mem_surface hA).mp hp).2
  rw [height] at h
  rcases le_total 0 (x 0:ℝ) with h₀ | h₀
  · rw [abs_of_nonneg h₀] at h
    refine ⟨1,Graph.near_upright.mpr ?_⟩
    unfold f
    convert h using 2
    ring
  rw [abs_of_nonpos h₀] at h
  refine ⟨2,Graph.near_upright.mpr ?_⟩
  rw [← abs_neg]
  unfold f
  convert h using 2
  ring

theorem screen (f : ↥Λ → ℝ) (hd : 8 ≤ d) (hp : flat A ⊆ Λ)
    (hg : ∀ i ∈ A, ∀ y ∈ Y, d ≤ dist (place i) y) (J : Finset Site) :
    Equator.Prior.cmi (ensemble (tilted f)) J (flat A) Y ≤
      Equator.Prior.cmi (ensemble (tilted f)) J (flat A) (surface hA Λ d) := by
  let C := Λ.filter fun p => height hA p < d/2-1
  have h₁ : flat A ⊆ C := by
    intro x hx
    refine mem_filter.mpr ⟨hp hx,?_⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have h := height_le hA (place i) hi
    rw [dist_self] at h
    linarith only [h,hd]
  have h₂ : Disjoint Y C := by
    refine disjoint_left.mpr fun y hy hcy => ?_
    obtain ⟨i,hi,he⟩ := nearest hA y
    rw [dist_comm] at he
    linarith only [hd,hg i hi y hy,he,(mem_filter.mp hcy).2]
  have h₃ : Disjoint (flat A) (surface hA Λ d) := disjoint_left.mpr fun _ hx ht => by
    linarith only [(mem_filter.mp (h₁ hx)).2,(abs_le.mp ((mem_surface hA).mp ht).2).1]
  have h₄ : ∀ x ∈ C, ∀ y ∈ Λ, Equator.Prior.Adjacent x y → y ∈ C ∪ surface hA Λ d := by
    intro x hx y hy he
    rcases lt_or_ge (height hA y) (d/2-1) with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨hy,h⟩)
    refine mem_union_right _ (mem_filter.mpr ⟨hy,abs_le.mpr ⟨by linarith only [h],?_⟩⟩)
    linarith only [height_step hA he,(mem_filter.mp hx).2]
  obtain ⟨h⟩ := tilted_split f h₄
  exact through h h₁ h₂ h₃ J

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Cut
end
