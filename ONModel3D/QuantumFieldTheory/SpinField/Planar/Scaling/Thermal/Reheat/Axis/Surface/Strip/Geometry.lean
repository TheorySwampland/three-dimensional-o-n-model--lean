module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Strip.Row
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! A signed gap between bounded supports gives one rectangular test.
Compactness fixes the end of the rectangle along the ultrafilter. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip

open Filter Metric UniqueCFT.Entropy
open Equator.Loop.Time Equator.Loop.Time.Light
open Lower.Duality (Inside Outside location location_eq)
open Light.Plane (mem_rectangle rectangle samplePoint rows_of_strip rowOn Framed nested)

private def coord (j : Fin 2) (z : ℂ) : ℝ := ![z.re,z.im] j

private theorem coord_dist (j : Fin 2) (z w : ℂ) : |coord j z - coord j w| ≤ dist z w := by
  rw [dist_eq_norm]
  fin_cases j
  · exact Complex.abs_re_le_norm (z-w)
  · exact Complex.abs_im_le_norm (z-w)

private theorem coord_point (t : ℕ → ℝ) (i : ℕ) (x : Sweep.Site) (j : Fin 2) :
    coord j (location (Real.exp (t i)/2) x) = (x j:ℝ) / Real.exp (t i) := by
  rw [location_eq, samplePoint, Real.exp_neg, div_eq_mul_inv, mul_comm]
  fin_cases j
  · change ((Real.exp (t i))⁻¹ • Sweep.embed x).re = _
    rw [Complex.smul_re, smul_eq_mul, Sweep.embed_re]
    rfl
  · change ((Real.exp (t i))⁻¹ • Sweep.embed x).im = _
    rw [Complex.smul_im, smul_eq_mul, Sweep.embed_im]
    rfl

variable {σ δ C : ℝ} {j : Fin 2}

private theorem cut (hσ : σ = 1 ∨ σ = -1) (j : Fin 2) (C u : ℝ) :
    ∃ a b : ℂ, (∀ z, (∀ k, |coord k z| ≤ C) → σ*coord j z ≤ u → z ∈ rectangle a b) ∧
      ∀ z ∈ rectangle a b, σ*coord j z ≤ u := by
  let l (k : Fin 2) := if k = j ∧ σ = -1 then -u else -C
  let h (k : Fin 2) := if k = j ∧ σ = 1 then u else C
  refine ⟨⟨l 0,l 1⟩, ⟨h 0,h 1⟩, fun z hz hu => ?_, fun z hz => ?_⟩
  · have hl (k : Fin 2) : l k ≤ coord k z := by
      unfold l
      split
      · next he =>
        rw [he.2, neg_one_mul] at hu
        rw [he.1]
        linarith
      · exact (abs_le.mp (hz k)).1
    have hh (k : Fin 2) : coord k z ≤ h k := by
      unfold h
      split
      · next he =>
        rw [he.2, one_mul] at hu
        exact he.1.symm ▸ hu
      · exact (abs_le.mp (hz k)).2
    exact mem_rectangle.mpr ⟨⟨hl 0,hl 1⟩, hh 0,hh 1⟩
  · have hz' (k) : l k ≤ coord k z ∧ coord k z ≤ h k := by
      obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := mem_rectangle.mp hz
      fin_cases k
      · exact ⟨h₁,h₃⟩
      · exact ⟨h₂,h₄⟩
    obtain ⟨hl,hu⟩ := hz' j
    rcases hσ with rfl | rfl
    · simpa [h] using hu
    · simp [l] at hl
      rw [neg_one_mul]
      linarith

private theorem cutoff (hC : 0 < C) (hδ : 0 < δ) (hσ : σ = 1 ∨ σ = -1)
    (f : Sweep.Site → ℂ) {B E : Finset Sweep.Site}
    (hB : ∀ x ∈ B, |coord j (f x)| ≤ C) (hE : ∀ x ∈ E, |coord j (f x)| ≤ C)
    (hgap : ∀ x ∈ B, ∀ y ∈ E, δ ≤ σ * (coord j (f y) - coord j (f x))) :
    ∃ u ∈ Set.Icc (-C-δ) C, (∀ x ∈ B, σ*coord j (f x) ≤ u) ∧ ∀ y ∈ E, u+δ ≤ σ*coord j (f y) := by
  have hb (x : ℝ) (hx : |x| ≤ C) : -C ≤ σ*x ∧ σ*x ≤ C := by
    refine abs_le.mp ?_
    rcases hσ with rfl | rfl <;> simpa using hx
  by_cases hem : B.Nonempty
  · obtain ⟨x,hx,hm⟩ := B.exists_max_image (fun x => σ*coord j (f x)) hem
    have hh := hb _ (hB x hx)
    refine ⟨_, ⟨(sub_le_self _ hδ.le).trans hh.1, hh.2⟩, hm, fun y hy => ?_⟩
    have he := hgap x hx y hy
    rw [mul_sub] at he
    linarith
  · refine ⟨-C-δ, ⟨le_rfl, by linarith⟩, fun x hx => (hem ⟨x,hx⟩).elim, fun y hy => ?_⟩
    rw [sub_add_cancel]
    exact (hb _ (hE y hy)).1

variable {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)} {t : ℕ → ℝ}
    {Q P : Patch} {X Y : Ultra.operators Wave.Layer}

set_option maxHeartbeats 680000 in
theorem rectangle_rows (hQ : Framed (nested U W) t Q) (hP : Framed (nested U W) t P)
    (hσ : σ = 1 ∨ σ = -1) (hδ : 0 < δ)
    (hgap : ∀ᶠ p : Index in nested U W, ∀ x ∈ Q p.1 p.2.1, ∀ y ∈ P p.1 p.2.1,
      δ * Real.exp (t p.1) ≤ σ * ((y j : ℝ) - (x j : ℝ)))
    (hX : Wave.On (nested U W) Q X) (hY : Wave.On (nested U W) P Y) :
    ∃ a b : ℂ, ∀ᶠ i in U, ∃ B E : Finset Sweep.Site,
      rowOn W X i B ∧ rowOn W Y i E ∧ Inside a b (Real.exp (t i)/2) B ∧
        Outside a b (δ/2) (Real.exp (t i)/2) E := by
  obtain ⟨C,hC,hrows⟩ := rows_of_strip hQ hP hgap hX hY
  obtain ⟨S,_,hS,hcover⟩ := (isCompact_Icc (a := -C-δ) (b := C)).finite_cover_balls
    (show 0 < δ/4 by linarith)
  have he : ∀ᶠ i in U, ∃ q ∈ S, ∃ B E : Finset Sweep.Site,
      rowOn W X i B ∧ rowOn W Y i E ∧
      (∀ x ∈ B, ∀ k, |coord k (location (Real.exp (t i)/2) x)| ≤ C) ∧
      (∀ x ∈ B, σ*coord j (location (Real.exp (t i)/2) x) ≤ q+δ/4) ∧
      ∀ y ∈ E, q+δ/4+δ/2 ≤ σ*coord j (location (Real.exp (t i)/2) y) := by
    filter_upwards [hrows] with i hi
    obtain ⟨B,E,hx,hy,hB,hE,hg⟩ := hi
    let f := location (Real.exp (t i)/2)
    have hj (x : Sweep.Site) (k) (h : |(x k:ℝ)| ≤ C * Real.exp (t i)) : |coord k (f x)| ≤ C := by
      unfold f
      rw [coord_point, abs_div, abs_of_pos (Real.exp_pos _),
        div_le_iff₀ (Real.exp_pos _)]
      exact h
    have hfg (x) (h : x ∈ B) (y) (h' : y ∈ E) :
        δ ≤ σ*(coord j (f y) - coord j (f x)) := by
      unfold f
      rw [coord_point,coord_point,← sub_div,← mul_div_assoc,le_div_iff₀ (Real.exp_pos _)]
      exact hg x h y h'
    obtain ⟨u,hu,hx',hy'⟩ := cutoff hC hδ hσ f
      (fun x h => hj x j (hB x h j)) (fun y h => hj y j (hE y h j)) hfg
    obtain ⟨q,hq,hq'⟩ := Set.mem_iUnion₂.mp (hcover hu)
    rw [mem_ball, Real.dist_eq, abs_lt] at hq'
    exact ⟨q,hq,B,E,hx,hy,fun x h k => hj x k (hB x h k),
      fun x h => (hx' x h).trans (by linarith), fun y h => le_trans (by linarith) (hy' y h)⟩
  obtain ⟨q,_,hq⟩ := (Ultrafilter.eventually_exists_mem_iff hS).mp he
  obtain ⟨a,b,hin,hout⟩ := cut hσ j C (q+δ/4)
  refine ⟨a,b,?_⟩
  filter_upwards [hq] with i hi
  obtain ⟨B,E,hx,hy,hB,hcut,hE⟩ := hi
  refine ⟨B,E,hx,hy,fun x h => hin _ (hB x h) (hcut x h),fun y h z hz => ?_⟩
  have he := hE y h
  have hu := hout z hz
  have hd := abs_le.mp (coord_dist j (location (Real.exp (t i)/2) y) z)
  rcases hσ with rfl | rfl <;> linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip
end
