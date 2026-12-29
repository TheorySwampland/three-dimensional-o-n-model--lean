module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Contact.Collar
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Four nested rectangular collars share the centers of a finite
cover. An increasing parameter expands the open collars and shrinks the closed ones. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Grid.Parameter

open Set Metric
open Recovery.Plane.Contact (squareUnion_mono closure_squareUnion_subset thickening_squareUnion_closure)
open Scaling.Equator.Loop.Time.Lower.Contact (squareUnion squareUnion_open squareUnion_window rectangular_collar)

def clip (t : ℝ) : ℝ := min 1 (max 0 t)

theorem clip_mem (t : ℝ) : clip t ∈ Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

theorem clip_mono : Monotone clip := fun _ _ h => min_le_min_left _ (max_le_max_left _ h)

theorem clip_eq {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : clip t = t := by
  rw [clip,max_eq_right ht.1,min_eq_right ht.2]

theorem clip_lt {t u : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (htu : t < u) : clip t < clip u := by
  rw [clip_eq ⟨ht.1.le,ht.2.le⟩,clip]
  exact lt_min ht.2 (htu.trans_le (le_max_right _ _))

structure Collar (K E : Set ℂ) where
  centers : Finset ℂ
  radius : ℝ
  positive : 0 < radius
  cover : K ⊆ squareUnion centers radius
  room : closure (squareUnion centers (2*radius)) ⊆ E

theorem exists_collar {K E : Set ℂ} (hK : IsCompact K) (hE : IsOpen E) (he : K ⊆ E) :
    Nonempty (Collar K E) := by
  obtain ⟨S,r,hr,hc,_,hR⟩ := rectangular_collar hK hE he
  exact ⟨⟨S,r,hr,hc,hR⟩⟩

namespace Collar

variable {K E : Set ℂ} (g : Collar K E)

def innerRadius (t : ℝ) : ℝ := (23/20 - clip t/20)*g.radius
def middleRadius (t : ℝ) : ℝ := (5/4 + clip t/20)*g.radius
def bufferRadius (t : ℝ) : ℝ := (31/20 - clip t/20)*g.radius
def outerRadius (t : ℝ) : ℝ := (7/4 + clip t/20)*g.radius

def A (t : ℝ) : Set ℂ := closure (squareUnion g.centers (g.innerRadius t))
def C (t : ℝ) : Set ℂ := squareUnion g.centers (g.middleRadius t)
def B (t : ℝ) : Set ℂ := closure (squareUnion g.centers (g.bufferRadius t))
def D (t : ℝ) : Set ℂ := squareUnion g.centers (g.outerRadius t)

theorem A_closed (t : ℝ) : IsClosed (g.A t) := isClosed_closure
theorem B_closed (t : ℝ) : IsClosed (g.B t) := isClosed_closure
theorem C_open (t : ℝ) : IsOpen (g.C t) := squareUnion_open _ _
theorem D_open (t : ℝ) : IsOpen (g.D t) := squareUnion_open _ _

theorem A_anti : Antitone g.A := fun t u h => closure_mono (squareUnion_mono _
  (mul_le_mul_of_nonneg_right (by linarith only [clip_mono h]) g.positive.le))

theorem B_anti : Antitone g.B := fun t u h => closure_mono (squareUnion_mono _
  (mul_le_mul_of_nonneg_right (by linarith only [clip_mono h]) g.positive.le))

theorem C_mono : Monotone g.C := fun t u h => squareUnion_mono _
  (mul_le_mul_of_nonneg_right (by linarith only [clip_mono h]) g.positive.le)

theorem D_mono : Monotone g.D := fun t u h => squareUnion_mono _
  (mul_le_mul_of_nonneg_right (by linarith only [clip_mono h]) g.positive.le)

theorem bufferRadius_lt {t u : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (htu : t < u) :
    g.bufferRadius u < g.bufferRadius t :=
  mul_lt_mul_of_pos_right (by linarith only [clip_lt ht htu]) g.positive

theorem nested (t : ℝ) :
    K ⊆ interior (g.A t) ∧ closure (g.A t) ⊆ g.C t ∧
      closure (g.C t) ⊆ interior (g.B t) ∧ closure (g.B t) ⊆ g.D t ∧
      closure (g.D t) ⊆ E := by
  have ht := clip_mem t
  have ha : g.radius ≤ g.innerRadius t := by
    unfold innerRadius
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ 23/20-clip t/20 by linarith only [ht.2]) g.positive.le
  have hc : g.innerRadius t < g.middleRadius t :=
    mul_lt_mul_of_pos_right (by linarith only [ht.1]) g.positive
  have hb : g.middleRadius t < g.bufferRadius t :=
    mul_lt_mul_of_pos_right (by linarith only [ht.2]) g.positive
  have hd : g.bufferRadius t < g.outerRadius t :=
    mul_lt_mul_of_pos_right (by linarith only [ht.1]) g.positive
  have he : g.outerRadius t ≤ 2*g.radius :=
    mul_le_mul_of_nonneg_right (by linarith only [ht.2]) g.positive.le
  refine ⟨g.cover.trans ((squareUnion_mono g.centers ha).trans
    (interior_maximal subset_closure (squareUnion_open _ _))),?_,
    (closure_squareUnion_subset _ hb).trans
      (interior_maximal subset_closure (squareUnion_open _ _)),?_,
    (closure_mono (squareUnion_mono g.centers he)).trans g.room⟩
  · rw [(g.A_closed t).closure_eq]
    exact closure_squareUnion_subset _ hc
  · rw [(g.B_closed t).closure_eq]
    exact closure_squareUnion_subset _ hd

/-- For a strict parameter increase starting inside the unit interval,
the four directional containments have a common positive margin. -/
theorem buffer {t u : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (htu : t < u) :
    ∃ e > 0, thickening e (g.C t) ⊆ g.C u ∧ thickening e (g.D t) ⊆ g.D u ∧
      thickening e (g.A u) ⊆ g.A t ∧ thickening e (g.B u) ⊆ g.B t := by
  let e := (clip u-clip t)/20*g.radius
  have he : 0 < e := mul_pos (div_pos (sub_pos.mpr (clip_lt ht htu)) (by norm_num)) g.positive
  have hC : e = g.middleRadius u - g.middleRadius t := by unfold e middleRadius; ring
  have hD : e = g.outerRadius u - g.outerRadius t := by unfold e outerRadius; ring
  have hA : e = g.innerRadius t - g.innerRadius u := by unfold e innerRadius; ring
  have hB : e = g.bufferRadius t - g.bufferRadius u := by unfold e bufferRadius; ring
  refine ⟨e,he,?_,?_,?_,?_⟩
  · exact (thickening_subset_of_subset e subset_closure).trans
      (thickening_squareUnion_closure _ hC.le)
  · exact (thickening_subset_of_subset e subset_closure).trans
      (thickening_squareUnion_closure _ hD.le)
  · exact (thickening_squareUnion_closure _ hA.le).trans subset_closure
  · exact (thickening_squareUnion_closure _ hB.le).trans subset_closure

end Collar

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Grid.Parameter
end
