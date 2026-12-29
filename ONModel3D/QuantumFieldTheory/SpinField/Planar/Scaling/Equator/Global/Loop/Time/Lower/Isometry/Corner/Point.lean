module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Isometry.Square
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Corner.Tube
import UniqueCFT.Entropy.Contact.Motion
import Mathlib.Tactic

/-! Convert two-axis rectangular commutation into Euclidean point locality. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Surface

open Filter MeasureTheory Set
open Recovery.Plane.Cone
open UniqueCFT.Geometry.Wedge
open UniqueCFT.Entropy.PulseWord.Algebra (Apart conjugate_mem)
open Light.Plane (nested_le localNet time rectangle mem_rectangle)
open NonGaussian (betaChi)
open Symmetry (Flip)

private def window (x : ℂ) (ε : ℝ) : Set ℂ :=
  Complex.re ⁻¹' Ioo (x.re-ε) (x.re+ε) ∩ Complex.im ⁻¹' Ioo (x.im-ε) (x.im+ε)

private theorem window_open (x : ℂ) (ε : ℝ) : IsOpen (window x ε) :=
  (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_Ioo.preimage Complex.continuous_im)

private theorem window_mem (x : ℂ) {ε : ℝ} (hε : 0 < ε) : x ∈ window x ε := by
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith only [hε]

private theorem window_subset (x : ℂ) (ε : ℝ) :
    window x ε ⊆ rectangle ⟨x.re-ε,x.im-ε⟩ ⟨x.re+ε,x.im+ε⟩ := by
  intro z hz
  exact mem_rectangle.mpr ⟨⟨hz.1.1.le,hz.2.1.le⟩,hz.1.2.le,hz.2.2.le⟩

private theorem dist_coord (x y : ℂ) :
    dist x y = Corner.distance (x.re-y.re) (x.im-y.im) := by
  simp only [dist_eq_norm,Complex.norm_def,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Corner.distance,pow_two]

private theorem smaller_gaps {p q u : ℝ} (hp : 0 < p) (hq : 0 < q) (hu₀ : 0 ≤ u)
    (hu : u < Corner.distance p q) :
    ∃ g j ε : ℝ, 0 < g ∧ 0 < j ∧ 0 < ε ∧ g < p-2*ε ∧ j < q-2*ε ∧ u < Corner.distance g j := by
  let D := Corner.distance p q
  have hD : 0 < D := Corner.distance_pos hp
  let k := (u/D+1)/2
  have hk₀ : 0 < k := by dsimp only [k]; linarith only [div_nonneg hu₀ hD.le]
  have hk₁ : k < 1 := by
    dsimp only [k]
    linarith only [(div_lt_one hD).mpr hu]
  let g := k*p
  let j := k*q
  have hg : g < p := mul_lt_of_lt_one_left hp hk₁
  have hj : j < q := mul_lt_of_lt_one_left hq hk₁
  let ε := min (p-g) (q-j)/4
  have hε : 0 < ε := div_pos (lt_min (sub_pos.mpr hg) (sub_pos.mpr hj)) (by norm_num)
  have hg' : g < p-2*ε := by
    dsimp only [ε]
    linarith only [hg,min_le_left (p-g) (q-j)]
  have hj' : j < q-2*ε := by
    dsimp only [ε]
    linarith only [hj,min_le_right (p-g) (q-j)]
  refine ⟨g,j,ε,mul_pos hk₀ hp,mul_pos hk₀ hq,hε,hg',hj',?_⟩
  have he : Corner.distance g j = k*D := by
    dsimp only [g,j,D,Corner.distance]
    rw [show (k*p)^2+(k*q)^2 = k^2*(p^2+q^2) by ring,Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq hk₀.le]
  rw [he]
  have hm := div_mul_cancel₀ u hD.ne'
  change u < D at hu
  dsimp only [k]
  nlinarith only [hm,hu]

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} (hν : IsFreeBoundaryState betaChi ν)
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop) {t : ℕ → ℝ} (ht : Tendsto t U atTop)

local notation "hV" => nested_le U hW
local notation "M" => localNet hν hV ht
local notation "τ" => time hν hV ht
local notation "T₀" => Physical.translation hν hW ht

theorem speed_of_positive
    (hc : ∀ a b c d : ℂ, ∀ g j u : ℝ, 0 < g → 0 < j →
      g < c.re-b.re → j < c.im-b.im → |u| < Corner.distance g j →
      ∀ X ∈ M (rectangle a b), ∀ Y ∈ M (rectangle c d),
        Commute X (τ (u:ℂ) * Y * τ (-(u:ℂ)))) : Speed T₀ M := by
  have reflected (a b c d : ℂ) (g j u : ℝ) (hg : 0 < g) (hj : 0 < j)
      (hgr : g < c.re-b.re) (hji : j < a.im-d.im) (hu : |u| < Corner.distance g j) :
      ∀ X ∈ M (rectangle a b), ∀ Y ∈ M (rectangle c d),
        Commute X (τ (u:ℂ) * Y * τ (-(u:ℂ))) := by
    intro X hX Y hY
    let e := Flip.reflect.shift hν hW ht
    have hmap {p q : ℂ} {Z} (hZ : Z ∈ M (rectangle p q)) :
        e.conjStarAlgEquiv Z ∈ M (rectangle ⟨p.re,-q.im⟩ ⟨q.re,-p.im⟩) := by
      rw [← Flip.reflect_rectangle,← Flip.reflect.image hν hW ht]
      exact conjugate_mem e hZ
    have hji' : j < -d.im - -a.im := by linarith only [hji]
    have h := hc ⟨a.re,-b.im⟩ ⟨b.re,-a.im⟩ ⟨c.re,-d.im⟩ ⟨d.re,-c.im⟩
      g j u hg hj hgr hji' hu _ (hmap hX) _ (hmap hY)
    apply e.conjStarAlgEquiv.injective
    simp only [map_mul]
    have hp : e.conjStarAlgEquiv.toRingEquiv (τ u) = τ u :=
      Flip.reflect.time_image hν hW ht (by simp)
    have hn : e.conjStarAlgEquiv.toRingEquiv (τ (-(u:ℂ))) = τ (-(u:ℂ)) :=
      Flip.reflect.time_image hν hW ht (by simp)
    rw [hp,hn]
    exact h.eq
  have ordered (s r : ℝ) (x y : ℂ) (hx : x.re < y.re) (hy : x.im ≠ y.im) (h : |s-r| < dist x y) :
      ∃ D E : Set ℂ, IsOpen D ∧ x ∈ D ∧ IsOpen E ∧ y ∈ E ∧
        Apart (stage T₀ M s D) (stage T₀ M r E) := by
    have hp : 0 < y.re-x.re := sub_pos.mpr hx
    have hq : 0 < |y.im-x.im| := abs_pos.mpr (sub_ne_zero.mpr hy.symm)
    have hdist : dist x y = Corner.distance (y.re-x.re) |y.im-x.im| := by
      rw [dist_comm,dist_coord]
      simp only [Corner.distance,sq_abs]
    have htime : |r-s| < Corner.distance (y.re-x.re) |y.im-x.im| := by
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
      rw [Physical.translation_time,Physical.translation_time,← neg_sub r s,Complex.ofReal_neg]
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
    · exact conjugate_mono _ (Light.Plane.localNet_mono hν hV ht (window_subset x ε))
    · exact conjugate_mono _ (Light.Plane.localNet_mono hν hV ht (window_subset y ε))
  intro s r x y hxy
  by_cases h : |s-r| < |x.re-y.re| ∨ |s-r| < |x.im-y.im|
  · exact square hν hW ht s r x y h
  have hre : x.re ≠ y.re := by
    intro he
    have hd : dist x y = |x.im-y.im| := by
      rw [dist_coord,he,sub_self,Corner.distance,zero_pow (by decide : 2 ≠ 0),zero_add,Real.sqrt_sq_eq_abs]
    exact h (Or.inr (hd ▸ hxy))
  have him : x.im ≠ y.im := by
    intro he
    have hd : dist x y = |x.re-y.re| := by
      rw [dist_coord,he,sub_self,Corner.distance,zero_pow (by decide : 2 ≠ 0),add_zero,Real.sqrt_sq_eq_abs]
    exact h (Or.inl (hd ▸ hxy))
  rcases lt_or_gt_of_ne hre with hx | hx
  · exact ordered s r x y hx him hxy
  · have hxy' : |r-s| < dist y x := by rwa [abs_sub_comm r s,dist_comm y x]
    obtain ⟨E,D,he,hy,hd,hx,ha⟩ := ordered r s y x hx him.symm hxy'
    exact ⟨D,E,hd,hx,he,hy,ha.symm⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Surface
end
