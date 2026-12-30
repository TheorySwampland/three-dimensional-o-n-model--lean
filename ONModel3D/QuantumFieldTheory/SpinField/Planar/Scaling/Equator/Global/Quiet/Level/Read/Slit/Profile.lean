module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Slit.Levels
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A Lipschitz lower bound on the distance to the far record
gives dyadic levels. At each level the close sites fit into a bounded
number of cubes with size comparable to the local gap. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Slit

open Finset Real StatisticalMechanics Wall
open Window.Bridge (in_cube)
open scoped Classical

variable {m d k w i j : ℕ} {P T Y : Finset Site} {a : Site → ℝ}

def mesh (w i : ℕ) := 2^i*w

theorem mesh_mono (w : ℕ) : Monotone (mesh w) :=
  fun _ _ h => Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) h)

theorem mesh_pos (hw : 0 < w) (j : ℕ) : 0 < mesh w j := by unfold mesh; positivity

theorem mesh_next (w i : ℕ) : mesh w (i+1) = 2*mesh w i := by unfold mesh; ring

def Fits (d w : ℕ) (Y : Finset Site) : Prop :=
  ∃ Z : Finset Site, Z.card ≤ d ∧ ∀ x ∈ Y, ∃ z ∈ Z, dist x z ≤ (d:ℝ)*w

theorem Fits.bound (h : Fits d w Y) (hw : 0 < w) :
    (Grid.labels w Y).card ≤ d*(2*d+3)^3 := by
  obtain ⟨Z,hz,hZ⟩ := h
  let U := fun z => move z (box ((d+1)*w))
  have hs : Grid.filled w Y ⊆ Z.biUnion U := by
    intro x hx
    obtain ⟨y,hy,hd⟩ := Grid.near hw hx
    obtain ⟨z,hz,he⟩ := hZ y hy
    refine mem_biUnion.mpr ⟨z,hz,in_cube.mpr ?_⟩
    push_cast
    linarith only [hd,he,dist_triangle x y z]
  have hu (z : Site) (_ : z ∈ Z) : (U z).card ≤ (2*d+3)^3 * w^3 := by
    unfold U
    rw [move,card_map,StatisticalMechanics.PhaseDiagram.Pressure.box_card,← mul_pow]
    exact Nat.pow_le_pow_left (by nlinarith) _
  have hc := (card_le_card hs).trans (card_biUnion_le_card_mul Z U _ hu)
  rw [Grid.filled_card hw,← mul_assoc] at hc
  exact (le_of_mul_le_mul_right hc (pow_pos hw 3)).trans (Nat.mul_le_mul_right _ hz)

structure Profile (m d k w : ℕ) (P T : Finset Site) (a : Site → ℝ) : Prop where
  pos : 0 < w
  lower : ∀ x ∈ P, 128*(w:ℝ) ≤ a x
  upper : ∀ x ∈ P, a x < 128*(mesh w k:ℝ)
  slope : ∀ x ∈ P, ∀ y ∈ P, a y ≤ a x + dist x y
  room : ∀ x ∈ P, ∀ z, dist z x ≤ a x → z ∈ box m
  gap : ∀ x ∈ P, ∀ y ∈ T, a x ≤ 16*dist x y
  cover : ∀ i < k, Fits d (mesh w i)
    (P.filter fun x => a x < 128*(mesh w (i+1):ℝ))

def strip (P : Finset Site) (a : Site → ℝ) (w i : ℕ) :=
  P.filter fun x => 128*(mesh w i:ℝ) ≤ a x ∧ a x < 128*(mesh w (i+1):ℝ)

theorem strip_interval {b : ℝ} (h₁ : 128*(w:ℝ) ≤ b) (h₂ : b < 128*(mesh w k:ℝ)) :
    ∃ i < k, 128*(mesh w i:ℝ) ≤ b ∧ b < 128*(mesh w (i+1):ℝ) := by
  induction k with
  | zero => simp [mesh] at h₂; exact (h₂.not_ge h₁).elim
  | succ k ih =>
    rcases le_or_gt (128*(mesh w k:ℝ)) b with h|h
    · exact ⟨k,by omega,h,h₂⟩
    obtain ⟨i,hi,he⟩ := ih h
    exact ⟨i,by omega,he⟩

theorem strip_disjoint (P : Finset Site) (a : Site → ℝ) (w : ℕ) (h : i < j) :
    Disjoint (strip P a w i) (strip P a w j) := by
  refine disjoint_left.mpr fun x hi hj => ?_
  have he : (mesh w (i+1):ℝ) ≤ mesh w j := Nat.cast_le.mpr (mesh_mono w h)
  exact (mem_filter.mp hi).2.2.not_ge
    ((mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 128)).trans (mem_filter.mp hj).2.1)

namespace Profile

variable (h : Profile m d k w P T a)

include h in
theorem ready (i : ℕ) : Grid.Ready m (mesh w i) T (strip P a w i) := by
  refine ⟨mesh_pos h.pos _,fun x hx z hz => h.room x (mem_filter.mp hx).1 z ?_,fun x hx y hy => ?_⟩
  · have he := in_cube.mp hz
    push_cast at he
    linarith only [he,(mem_filter.mp hx).2.1,Nat.cast_nonneg (α := ℝ) (mesh w i)]
  have he : 0 < (mesh w i:ℝ) := Nat.cast_pos.mpr (mesh_pos h.pos _)
  linarith only [he,(mem_filter.mp hx).2.1,h.gap x (mem_filter.mp hx).1 y hy]

include h in
theorem spread (hij : i+2 ≤ j) {x y : Site}
    (hx : x ∈ strip P a w i) (hy : y ∈ strip P a w j) :
    33*(mesh w i:ℝ) + 33*(mesh w j:ℝ) < dist x y := by
  have h₁ := (mem_filter.mp hx).2.2
  have h₂ : (mesh w (i+1+1):ℝ) ≤ mesh w j := Nat.cast_le.mpr (mesh_mono w hij)
  simp only [mesh_next,Nat.cast_mul,Nat.cast_ofNat] at h₁ h₂
  linarith only [h₁,h₂,h.slope x (mem_filter.mp hx).1 y (mem_filter.mp hy).1,
    (mem_filter.mp hy).2.1,Nat.cast_nonneg (α := ℝ) (mesh w i)]

def levels : Levels m (d*(2*d+3)^3) k P T where
  layer i := strip P a w i.val
  width i := mesh w i.val
  inside _ := filter_subset ..
  cover x hx := by
    obtain ⟨i,hi,he⟩ := strip_interval (h.lower x hx) (h.upper x hx)
    exact ⟨⟨i,hi⟩,mem_filter.mpr ⟨hx,he⟩⟩
  disjoint i j hne := by
    rcases lt_or_gt_of_ne (fun e : i.val = j.val => hne (Fin.ext e)) with h|h
    · exact strip_disjoint P a w h
    exact (strip_disjoint P a w h).symm
  ready i := h.ready i.val
  bound i := by
    refine Fits.bound ?_ (mesh_pos h.pos _)
    obtain ⟨Z,hz,hZ⟩ := h.cover i.val i.isLt
    refine ⟨Z,hz,fun x hx => ?_⟩
    exact hZ x (mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2.2⟩)
  gap _ _ h' _ hx _ hy := h.spread h' hx hy

end Profile

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Slit
end
