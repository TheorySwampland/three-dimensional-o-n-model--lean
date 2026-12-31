module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Symmetry.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Axial.Result
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Isometry.Corner.Point
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Isometry.Corner.Point
import Mathlib.Tactic.Linarith

/-! Swap the coordinates to obtain vertical locality. For a genuine
corner reflect one coordinate if needed and pass from rectangle gaps
to neighborhoods of the two specified points. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Length (Band)
open scoped Topology

open Set
open Equator.Loop.Time
open Lower.Symmetry (Flip)
open Lower.Surface (stage stage_apart square_speed window window_open window_mem window_subset
  dist_coord smaller_gaps)
open UniqueCFT.Geometry.Wedge
open UniqueCFT.Entropy.PulseWord.Algebra (Apart conjugate_mem)
open Light.Plane (nested_le rectangle)

variable (β : ℕ → Band) {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop) {t : ℕ → ℝ} (ht : Tendsto t U atTop)

local notation "hV" => nested_le U hW
local notation "M" => localNet β hV ht
local notation "τ" => time β hV ht
local notation "T₀" => Cone.Physical.translation β hW ht

theorem vertical {a b c d : ℂ} {u : ℝ} (hu : |u| < c.im - b.im) :
    ∀ X ∈ M (rectangle a b), ∀ Y ∈ M (rectangle c d),
      Commute X (τ (u : ℂ) * Y * τ (-(u : ℂ))) := by
  intro X hX Y hY
  let e := Symmetry.shift Flip.swap β hW ht
  have hswap {p q : ℂ} {Z} (hZ : Z ∈ M (rectangle p q)) :
      e.conjStarAlgEquiv Z ∈ M (rectangle (Flip.swap.plane p) (Flip.swap.plane q)) := by
    rw [← Flip.swap_rectangle,← Symmetry.image Flip.swap β hW ht]
    exact conjugate_mem e hZ
  have he := Axial.horizontal β hW ht (a := Flip.swap.plane a) (b := Flip.swap.plane b)
    (c := Flip.swap.plane c) (d := Flip.swap.plane d) hu _ (hswap hX) _ (hswap hY)
  apply e.conjStarAlgEquiv.injective
  simp only [map_mul]
  have hp : e.conjStarAlgEquiv.toRingEquiv (τ u) = τ u :=
    Symmetry.time_image Flip.swap β hW ht (by simp)
  have hn : e.conjStarAlgEquiv.toRingEquiv (τ (-(u : ℂ))) = τ (-(u : ℂ)) :=
    Symmetry.time_image Flip.swap β hW ht (by simp)
  rw [hp,hn]
  exact he.eq

/-- Physical locality at any pair of points separated along at least one axis. -/
theorem square (s r : ℝ) (x y : ℂ) (h : |s-r| < |x.re-y.re| ∨ |s-r| < |x.im-y.im|) :
    ∃ D E : Set ℂ, IsOpen D ∧ x ∈ D ∧ IsOpen E ∧ y ∈ E ∧
      Apart (stage T₀ M s D) (stage T₀ M r E) := by
  refine square_speed (T := T₀) (localNet_mono β hV ht) ?_ s r x y h
  intro s r a b c d hu
  rw [Cone.Physical.translation_time,Cone.Physical.translation_time,← neg_sub r s,Complex.ofReal_neg]
  rcases hu with hx | hy
  · exact Axial.horizontal β hW ht hx
  · exact vertical β hW ht hy

theorem speed_of_positive
    (hc : ∀ a b c d : ℂ, ∀ g j u : ℝ, 0 < g → 0 < j →
      g < c.re-b.re → j < c.im-b.im → |u| < Lower.Corner.distance g j →
      ∀ X ∈ M (rectangle a b), ∀ Y ∈ M (rectangle c d),
        Commute X (τ (u:ℂ) * Y * τ (-(u:ℂ)))) : Lower.Surface.Speed T₀ M := by
  have reflected (a b c d : ℂ) (g j u : ℝ) (hg : 0 < g) (hj : 0 < j)
      (hgr : g < c.re-b.re) (hji : j < a.im-d.im) (hu : |u| < Lower.Corner.distance g j) :
      ∀ X ∈ M (rectangle a b), ∀ Y ∈ M (rectangle c d),
        Commute X (τ (u:ℂ) * Y * τ (-(u:ℂ))) := by
    intro X hX Y hY
    let e := Symmetry.shift Flip.reflect β hW ht
    have hmap {p q : ℂ} {Z} (hZ : Z ∈ M (rectangle p q)) :
        e.conjStarAlgEquiv Z ∈ M (rectangle ⟨p.re,-q.im⟩ ⟨q.re,-p.im⟩) := by
      rw [← Flip.reflect_rectangle,← Symmetry.image Flip.reflect β hW ht]
      exact conjugate_mem e hZ
    have hji' : j < -d.im - -a.im := by linarith only [hji]
    have h := hc ⟨a.re,-b.im⟩ ⟨b.re,-a.im⟩ ⟨c.re,-d.im⟩ ⟨d.re,-c.im⟩
      g j u hg hj hgr hji' hu _ (hmap hX) _ (hmap hY)
    apply e.conjStarAlgEquiv.injective
    simp only [map_mul]
    have hp : e.conjStarAlgEquiv.toRingEquiv (τ u) = τ u :=
      Symmetry.time_image Flip.reflect β hW ht (by simp)
    have hn : e.conjStarAlgEquiv.toRingEquiv (τ (-(u:ℂ))) = τ (-(u:ℂ)) :=
      Symmetry.time_image Flip.reflect β hW ht (by simp)
    rw [hp,hn]
    exact h.eq
  have ordered (s r : ℝ) (x y : ℂ) (hx : x.re < y.re) (hy : x.im ≠ y.im) (h : |s-r| < dist x y) :
      ∃ D E : Set ℂ, IsOpen D ∧ x ∈ D ∧ IsOpen E ∧ y ∈ E ∧
        Apart (stage T₀ M s D) (stage T₀ M r E) := by
    have hp : 0 < y.re-x.re := sub_pos.mpr hx
    have hq : 0 < |y.im-x.im| := abs_pos.mpr (sub_ne_zero.mpr hy.symm)
    have hdist : dist x y = Lower.Corner.distance (y.re-x.re) |y.im-x.im| := by
      rw [dist_comm,dist_coord]
      simp only [Lower.Corner.distance,sq_abs]
    have htime : |r-s| < Lower.Corner.distance (y.re-x.re) |y.im-x.im| := by
      rwa [← hdist,abs_sub_comm r s]
    obtain ⟨g,j,ε,hg,hj,hε,hgap,hheight,hgj⟩ := smaller_gaps hp hq (abs_nonneg _) htime
    let a : ℂ := ⟨x.re-ε,x.im-ε⟩
    let b : ℂ := ⟨x.re+ε,x.im+ε⟩
    let c : ℂ := ⟨y.re-ε,y.im-ε⟩
    let d : ℂ := ⟨y.re+ε,y.im+ε⟩
    have hg' : g < c.re-b.re := by
      change g < (y.re-ε)-(x.re+ε)
      linarith only [hgap]
    have hrect : Apart (stage T₀ M s (rectangle a b)) (stage T₀ M r (rectangle c d)) := by
      apply stage_apart s r
      rw [Cone.Physical.translation_time,Cone.Physical.translation_time,← neg_sub r s,Complex.ofReal_neg]
      by_cases hxy : x.im < y.im
      · have hj' : j < c.im-b.im := by
          rw [abs_of_pos (sub_pos.mpr hxy)] at hheight
          change j < (y.im-ε)-(x.im+ε)
          linarith only [hheight]
        exact hc a b c d g j (r-s) hg hj hg' hj' hgj
      · have hneg : y.im-x.im ≤ 0 := sub_nonpos.mpr (le_of_not_gt hxy)
        have hj' : j < a.im-d.im := by
          rw [abs_of_nonpos hneg] at hheight
          change j < (x.im-ε)-(y.im+ε)
          linarith only [hheight]
        exact reflected a b c d g j (r-s) hg hj hg' hj' hgj
    refine ⟨window x ε,window y ε,window_open x ε,window_mem x hε,
      window_open y ε,window_mem y hε,hrect.mono ?_ ?_⟩
    · exact conjugate_mono _ (localNet_mono β hV ht (window_subset x ε))
    · exact conjugate_mono _ (localNet_mono β hV ht (window_subset y ε))
  intro s r x y hxy
  by_cases h : |s-r| < |x.re-y.re| ∨ |s-r| < |x.im-y.im|
  · exact square β hW ht s r x y h
  have hre : x.re ≠ y.re := by
    intro he
    have hd : dist x y = |x.im-y.im| := by
      rw [dist_coord,he,sub_self,Lower.Corner.distance,zero_pow (by decide : 2 ≠ 0),zero_add,Real.sqrt_sq_eq_abs]
    exact h (Or.inr (hd ▸ hxy))
  have him : x.im ≠ y.im := by
    intro he
    have hd : dist x y = |x.re-y.re| := by
      rw [dist_coord,he,sub_self,Lower.Corner.distance,zero_pow (by decide : 2 ≠ 0),add_zero,Real.sqrt_sq_eq_abs]
    exact h (Or.inl (hd ▸ hxy))
  rcases lt_or_gt_of_ne hre with hx | hx
  · exact ordered s r x y hx him hxy
  · have hxy' : |r-s| < dist y x := by rwa [abs_sub_comm r s,dist_comm y x]
    obtain ⟨E,D,he,hy,hd,hx,ha⟩ := ordered r s y x hx him.symm hxy'
    exact ⟨D,E,hd,hx,he,hy,ha.symm⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed
end
