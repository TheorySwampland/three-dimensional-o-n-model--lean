module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Geometry
import Mathlib.Tactic.Linarith

/-! Partition the pre-existing panel according to distance from the
candidate set. Only the intervening labels remain chargeable. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget

open MeasureTheory Finset StatisticalMechanics UniqueCFT.Entropy
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report


open LayerBridge.Surface (InRegion)
open scoped Classical

namespace Buffer

variable {ν : Channel.State} {J P Q U V W S : Finset Site}
    {r p : ℕ} {c : Site} {l h C : ℝ}

def near (W S : Finset Site) (l : ℝ) :=
  S.filter fun x => ∃ w ∈ W, dist x w ≤ l

def far (W S : Finset Site) (l : ℝ) :=
  S.filter fun x => ∀ w ∈ W, 2*l ≤ dist x w

def side (W S : Finset Site) (l : ℝ) := near W S l ∪ far W S l

def center (W S : Finset Site) (l : ℝ) := S \ side W S l

def inside (W S : Finset Site) (l : ℝ) := W ∪ near W S l

def outside (V W S : Finset Site) (l : ℝ) := V ∪ far W S l

def part (Y : Panel) (E : Finset Site) : Panel := ⟨E,Y.weight⟩

theorem side_subset : side W S l ⊆ S := union_subset (filter_subset _ _) (filter_subset _ _)

theorem center_bounds {x : Site} (hx : x ∈ center W S l) :
    (∀ y ∈ W, l < dist x y) ∧ ∃ y ∈ W, dist x y < 2*l := by
  obtain ⟨hs, hn⟩ := mem_sdiff.mp hx
  have h₁ : ¬ ∃ w ∈ W, dist x w ≤ l := fun h =>
    hn (mem_union_left _ (mem_filter.mpr ⟨hs,h⟩))
  have h₂ : ¬ ∀ w ∈ W, 2*l ≤ dist x w := fun h =>
    hn (mem_union_right _ (mem_filter.mpr ⟨hs,h⟩))
  push Not at h₁ h₂
  exact ⟨h₁,h₂⟩


theorem center_away (hv : ∀ x ∈ W, ∀ y ∈ V, 3*l ≤ dist x y) :
    ∀ x ∈ center W S l, ∀ y ∈ V ∪ W, l < dist x y := by
  intro x hx y hy
  obtain ⟨hn,w,hw,he⟩ := center_bounds hx
  rcases mem_union.mp hy with hy|hy
  · linarith only [hv w hw y hy, dist_triangle w x y, dist_comm x w, he]
  · exact hn y hy

theorem inside_distance (hl : 0 ≤ l) {x : Site} (hx : x ∈ inside W S l) :
    ∃ y ∈ W, dist x y ≤ l := by
  rcases mem_union.mp hx with hx|hx
  · exact ⟨x,hx,by rwa [dist_self]⟩
  · exact (mem_filter.mp hx).2

theorem remain (hl : 0 ≤ l) (hv : ∀ x ∈ W, ∀ y ∈ V, 3*l ≤ dist x y) :
    ∀ x ∈ inside W S l, ∀ y ∈ outside V W S l, l ≤ dist x y := by
  intro x hx y hy
  obtain ⟨w,hw,he⟩ := inside_distance hl hx
  have h : 2*l ≤ dist w y := by
    rcases mem_union.mp hy with hy|hy
    · linarith only [hv w hw y hy, hl]
    · rw [dist_comm]; exact (mem_filter.mp hy).2 w hw
  linarith only [h, dist_triangle w x y, dist_comm x w, he]

theorem local_cube {k : ℝ} (hk : 0 ≤ k) (hl : k ≤ 2 * r)
    (hw : W ⊆ move c (box (2*r))) :
    inside W S k ⊆ move c (box (4*r)) := by
  intro x hx
  obtain ⟨w,hw',he⟩ := inside_distance hk hx
  have hm := Bridge.in_cube.mp (hw hw')
  rw [Bridge.in_cube]
  push_cast at hm ⊢
  linarith only [hm, he, dist_triangle x w c, hl]


theorem part_union (Y : Panel) (E F : Finset Site) :
    (part Y (E ∪ F)).read = (part Y E).read ∪ (part Y F).read := image_union _ _

theorem split (Y : Panel) (W : Finset Site) (l : ℝ) :
    Y.read = (part Y (side W Y.support l)).read ∪ (part Y (center W Y.support l)).read := by
  rw [← part_union, center, union_sdiff_of_subset side_subset]
  rfl

def price (ν : Channel.State) (X : ℝ) (U V W : Finset Site) (Y : Panel) (l : ℝ) : ℝ :=
  cmi (Shell.H ν X U) (truth (V ∪ W) ∪ (part Y (side W Y.support l)).read)
    ∅ (part Y (center W Y.support l)).read

theorem charge (hν : InRegion betaChi U ν) (X : ℝ) (Y : Panel) (hl : 0 < l)
    (hv : ∀ x ∈ W, ∀ y ∈ J ∪ P, 3*l ≤ dist x y)
    (ha : J ∪ P ⊆ U) (hw : W ⊆ U) (hs : Y.support ⊆ U)
    (s : Split ν (outside (J ∪ P) W Y.support l) (inside W Y.support l) C) :
    cmi (Shell.H ν X U) (truth P) (truth J ∪ Y.read) (truth W) ≤
      C + price ν X U (J ∪ P) W Y l := by
  let A := truth J ∪ (part Y (far W Y.support l)).read
  let B := (part Y (near W Y.support l)).read
  let D := (part Y (center W Y.support l)).read

  have hA : sites A ⊆ outside (J ∪ P) W Y.support l := by
    unfold A
    rw [sites_union, sites_truth, sites_read]
    exact union_subset_union subset_union_left (Subset.refl _)
  have hB : sites B ⊆ inside W Y.support l := by
    unfold B
    rw [sites_read]
    exact subset_union_right
  have h₁ : outside (J ∪ P) W Y.support l ⊆ U :=
    union_subset ha ((filter_subset _ _).trans hs)
  have h₂ : inside W Y.support l ⊆ U :=
    union_subset hw ((filter_subset _ _).trans hs)
  have hd : Disjoint (outside (J ∪ P) W Y.support l) (inside W Y.support l) := by
    refine disjoint_left.mpr fun x hx hy => ?_
    exact hl.not_ge ((remain hl.le hv x hy x hx).trans_eq (dist_self x))
  have he : (A ∪ truth P) ∪ (B ∪ truth W) =
      truth (J ∪ P ∪ W) ∪ (part Y (side W Y.support l)).read := by
    simp only [A, B, truth_union, side, part_union]
    ac_rfl
  have hf : Disjoint ((A ∪ truth P) ∪ (B ∪ truth W)) D := by
    rw [he]
    exact disjoint_union_left.mpr ⟨truth_read _ _, read_disjoint disjoint_sdiff⟩
  have hg : truth J ∪ Y.read = A ∪ B ∪ D := by
    rw [split Y W l, side, part_union]
    unfold A B D
    ac_rfl
  have hh := s.condition hν X h₁ h₂ hd
    (show P ⊆ outside (J ∪ P) W Y.support l from subset_union_right.trans subset_union_left)
    (show W ⊆ inside W Y.support l from subset_union_left) hA hB hf
  rw [he] at hh
  rw [hg]
  exact hh


theorem finite {Λ : Finset Site} (σ : SpinConfiguration 2) (X : ℝ) (Y : Panel)
    (hC : FiniteCover C p) (hr : 0 < r) (hh : 0 < h) (hu : h ≤ 1)
    (hν : InRegion betaChi U (volumeLaw betaChi Λ 0 σ)) (hi : neighborhood U ⊆ Λ)
    (hv : ∀ x ∈ W, ∀ y ∈ J ∪ P, 3*(h*r) ≤ dist x y)
    (ha : J ∪ P ⊆ U) (hw : W ⊆ U) (hs : Y.support ⊆ U)
    (hc : W ⊆ move c (box (2*r))) :
    cmi (Shell.H (volumeLaw betaChi Λ 0 σ) X U) (truth P) (truth J ∪ Y.read) (truth W) ≤
      C * (1/h)^p + price (volumeLaw betaChi Λ 0 σ) X U (J ∪ P) W Y (h*r) := by
  have hl : 0 < h * r := mul_pos hh (Nat.cast_pos.mpr hr)
  have h₁ : outside (J ∪ P) W Y.support (h*r) ⊆ U :=
    union_subset ha ((filter_subset _ _).trans hs)
  have h₂ : inside W Y.support (h*r) ⊆ U :=
    union_subset hw ((filter_subset _ _).trans hs)
  obtain ⟨s⟩ := hC r hr c _ _ Λ σ h hh hu
    (local_cube hl.le (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)) hc)
    (fun x hx y hy => (remain hl.le hv x hx y hy).trans_eq (dist_eq_norm x y))
    ((Layer.Ramp.neighbors (union_subset h₁ h₂)).trans hi)
  exact charge hν X Y hl hv ha hw hs s

end Buffer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget
end
