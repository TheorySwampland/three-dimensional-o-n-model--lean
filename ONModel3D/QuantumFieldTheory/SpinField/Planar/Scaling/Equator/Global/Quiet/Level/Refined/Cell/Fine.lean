module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cell.Pack
import Mathlib.Tactic.Linarith

/-! Additional small balls refine an arbitrary finite circular
partition. Two well separated pairs of resulting cells can always
be connected using a shorter distance threshold. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cell

open Set Metric
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {A B E F : Set ℂ} {z : ℂ} {r : ℝ}
    {ι : Type*}

variable {D : ι → Set ℂ} {i j : ι}

def Fine (D : ι → Set ℂ) (r : ℝ) : Prop :=
  ∀ i, ∀ z ∈ D i, ∀ w ∈ D i, dist z w ≤ r

def apart (D : ι → Set ℂ) (r : ℝ) (i j : ι) : Prop :=
  i ≠ j ∧ ∀ z ∈ D i, ∀ w ∈ D j, r < dist z w

theorem apart.flip (h : apart D r i j) : apart D r j i :=
  ⟨h.1.symm,fun z hz w hw => (h.2 w hw z hz).trans_eq (dist_comm ..)⟩

theorem apart.shrink (hr : 0 < r) (h : apart D (3*r) i j) : apart D r i j :=
  ⟨h.1,fun _ hz _ hw => (show r < 3*r by linarith only [hr]).trans (h.2 _ hz _ hw)⟩

theorem Fine.separation (g : Fine D r) (hr : 0 < r) :
    Valuation.Separation (apart D r) (apart D (3*r)) := by
  refine ⟨fun h => h.1,fun h => h.flip,fun h => h.shrink hr,?_⟩
  intro i j k l _ h
  by_cases hik : i = k
  · exact .inr (hik.symm ▸ h.shrink hr)
  by_cases hil : i = l
  · exact .inl (hil.symm ▸ (h.shrink hr).flip)
  by_contra h'
  obtain ⟨h₁,h₂⟩ := not_or.mp h'
  have hk : ¬ ∀ z ∈ D i, ∀ w ∈ D k, r < dist z w := fun he => h₁ ⟨hik,he⟩
  have hl : ¬ ∀ z ∈ D i, ∀ w ∈ D l, r < dist z w := fun he => h₂ ⟨hil,he⟩
  push Not at hk hl
  obtain ⟨z,hz,w,hw,hzw⟩ := hk
  obtain ⟨u,hu,v,hv,huv⟩ := hl
  linarith only [g i z hz u hu,h.2 w hw v hv,hzw,huv,dist_triangle w z v,dist_triangle z u v,
    dist_comm w z]

def refineWith (D : ι → Set ℂ) (B : Set ℂ) (r : ℝ) : ι ⊕ B → Set ℂ :=
  Sum.elim D fun z => ball z.val (r/2)

theorem refine_open (ho : ∀ i, IsOpen (D i)) (B : Set ℂ) (r : ℝ) :
    ∀ j, IsOpen (refineWith D B r j) := by
  rintro (i|z)
  · exact ho i
  · exact isOpen_ball

theorem refine_seam (w : Seamless M) (hs : ∀ i, Seam M (frontier (D i)))
    (B : Set ℂ) (hr : 0 < r) :
    ∀ j, Seam M (frontier (refineWith D B r j)) := by
  rintro (i|z)
  · exact hs i
  · exact disk w z.val (half_pos hr)

theorem covering (ha : Bornology.IsBounded A) (hr : 0 < r) :
    ∃ B : Set ℂ, B.Finite ∧ A ⊆ ⋃ z ∈ B, ball z (r/2) := by
  obtain ⟨B,_,hf,hs⟩ := exists_finite_cover_balls_of_isCompact_closure
    ha.isCompact_closure (half_pos hr)
  exact ⟨B,hf,hs⟩

theorem refine_fine [DecidableEq ι] [Fintype ι] [DecidableEq B] [Fintype B]
    (ho : ∀ i, IsOpen (D i)) (hc : A ⊆ ⋃ z ∈ B, ball z (r/2)) :
    Fine (tile A (refineWith D B r)) r := by
  intro S z hz w hw
  obtain ⟨u,hu,hzu⟩ := mem_iUnion₂.mp (hc hz.1)
  let i : ι ⊕ B := Sum.inr ⟨u,hu⟩
  have he : code (refineWith D B r) z = code (refineWith D B r) w :=
    ((tile_mem (refine_open ho B r)).mp hz).2.2.trans
      ((tile_mem (refine_open ho B r)).mp hw).2.2.symm
  have hw' : w ∈ ball u (r/2) := by
    have hi : i ∈ code (refineWith D B r) z := code_mem.mpr hzu
    rw [he] at hi
    exact (code_mem (D := refineWith D B r)).mp hi
  linarith only [mem_ball.mp hzu,mem_ball.mp hw',dist_triangle_right z w u]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cell
