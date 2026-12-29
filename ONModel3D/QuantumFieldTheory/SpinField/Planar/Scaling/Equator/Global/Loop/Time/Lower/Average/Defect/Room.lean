module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Average.Defect.Definition

/-! Centering the integer defect window on a physical rectangle. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Average.Defect

open UniqueCFT.Entropy
open Duality (location Inside Outside)
open Light.Plane (mem_rectangle)
open Light.Slab.Angular (edgeNeighbourhood edgeStarts edgeStep mem_edgeStarts)

private theorem neighbour {B : Finset Sweep.Site} {z : Sweep.Site}
    (hz : z ∈ edgeNeighbourhood B) : ∃ x ∈ B, ∀ i, |z i-x i| ≤ 1 := by
  have hstep (i j : Fin 2) : |edgeStep j i| ≤ 1 := by
    by_cases hij : i = j <;> simp [edgeStep, hij]
  obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hz
  rcases Finset.mem_union.mp hj with hz | hz
  · rcases mem_edgeStarts.mp hz with h | h
    · exact ⟨z,h,by simp⟩
    · refine ⟨z+edgeStep j,h,fun i => ?_⟩
      simpa only [Pi.add_apply, sub_add_cancel_left, abs_neg] using hstep i j
  · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    rcases mem_edgeStarts.mp hx with h | h
    · refine ⟨x,h,fun i => ?_⟩
      simpa only [Pi.add_apply, add_sub_cancel_left] using hstep i j
    · exact ⟨x+edgeStep j,h,by simp⟩

private def coord (i : Fin 2) (z : ℂ) : ℝ := if i = 0 then z.re else z.im

private theorem coord_location {r : ℝ} (hr : 0 < r) (x : Sweep.Site) (i : Fin 2) :
    (x i : ℝ) = (2*r) * coord i (location r x) := by
  have h : (2*r : ℝ) ≠ 0 := by positivity
  have he : coord i (location r x) = (2*r)⁻¹ * x i := by
    fin_cases i <;> simp [coord, location]
  rw [he, ← mul_assoc, mul_inv_cancel₀ h, one_mul]

private def centered (r a b : ℝ) (d : ℕ) : ℤ := -⌊r*(a+b)-(d:ℝ)/2⌋

private theorem centered_bounds (r a b : ℝ) (d : ℕ) :
    0 ≤ (centered r a b d : ℝ)+r*(a+b)-(d:ℝ)/2 ∧
      (centered r a b d : ℝ)+r*(a+b)-(d:ℝ)/2 < 1 := by
  have h₁ := Int.floor_le (r*(a+b)-(d:ℝ)/2)
  have h₂ := Int.lt_floor_add_one (r*(a+b)-(d:ℝ)/2)
  simp only [centered, Int.cast_neg]
  constructor <;> linarith only [h₁,h₂]

private theorem centered_inside {r a b x : ℝ} {d A R : ℕ} {y : ℤ}
    (hr : 0 < r) (h₁ : a ≤ x) (h₂ : x ≤ b) (hy : |(y:ℝ)-(2*r)*x| ≤ 1)
    (hA : 2*r*(b-a)+32*R+6 ≤ A) :
    |2*(y+centered r a b d)-(d:ℤ)|+32*(R:ℤ)+2 ≤ (A:ℤ) := by
  have hc := centered_bounds r a b d
  have hy := abs_le.mp hy
  have h₁' := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 2*r by positivity)
  have h₂' := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ 2*r by positivity)
  have hs : |2*((y:ℝ)+(centered r a b d : ℝ))-(d:ℝ)| ≤ 2*r*(b-a)+4 := by
    rw [abs_le]
    exact ⟨by linarith only [hc.1,hy.1,h₁'], by linarith only [hc.2,hy.2,h₂']⟩
  exact_mod_cast (show |2*((y:ℝ)+(centered r a b d : ℝ))-(d:ℝ)|+32*R+2 ≤ A by
    linarith only [hs,hA])

private theorem centered_outside {r a b δ x : ℝ} {d : ℕ} {y : ℤ}
    (hr : 0 < r) (hy : (y:ℝ) = 2*r*x)
    (h₁ : 0 ≤ y+centered r a b d) (h₂ : y+centered r a b d < (d:ℤ))
    (hd : (d:ℝ)+2 ≤ 2*r*(b-a+δ/2)) : a-δ/4 ≤ x ∧ x ≤ b+δ/4 := by
  have h₁' : 0 ≤ (y:ℝ)+(centered r a b d : ℝ) := by exact_mod_cast h₁
  have h₂' : (y:ℝ)+(centered r a b d : ℝ) < (d:ℝ) := by exact_mod_cast h₂
  have hc := centered_bounds r a b d
  have hscale : 0 < 2*r := by positivity
  constructor
  · apply le_of_mul_le_mul_left _ hscale
    linarith only [h₁',hc.2,hy,hd]
  · apply le_of_mul_le_mul_left _ hscale
    linarith only [h₂',hc.1,hy,hd]

private theorem clamp_dist {a b x e : ℝ} (hab : a ≤ b) (he : 0 ≤ e)
    (h₁ : a-e ≤ x) (h₂ : x ≤ b+e) :
    |x-max a (min b x)| ≤ e := by
  rcases le_total a x with ha | ha
  · rcases le_total x b with hb | hb
    · simp [min_eq_right hb, max_eq_right ha, he]
    · rw [min_eq_left hb, max_eq_right hab, abs_of_nonneg (sub_nonneg.mpr hb)]
      linarith only [h₂]
  · rw [min_eq_right (ha.trans hab), max_eq_left ha, abs_of_nonpos (sub_nonpos.mpr ha)]
    linarith only [h₁]

/-- A two-coordinate translation places the changed bonds inside the guarded window
and places the entire finite exterior outside the defect. -/
theorem exists_shift {a b : ℂ} {r δ : ℝ} {B E : Finset Sweep.Site} {d u D F R : ℕ}
    (hr : 0 < r) (hδ : 0 < δ) (hB : Inside a b r B) (hE : Outside a b δ r E)
    (hx : 2*r*max 0 (b.re-a.re)+32*R+6 ≤ D)
    (hy : 2*r*max 0 (b.im-a.im)+32*R+6 ≤ F)
    (hdu : (d:ℝ)+2 ≤ 2*r*(max 0 (b.re-a.re)+δ/2))
    (huu : (u:ℝ)+2 ≤ 2*r*(max 0 (b.im-a.im)+δ/2)) :
    ∃ shift : Sweep.Site,
      (∀ z ∈ edgeNeighbourhood B,
        |2*(z 0+shift 0)-(d:ℤ)|+32*(R:ℤ)+2 ≤ (D:ℤ) ∧
        |2*(z 1+shift 1)-(u:ℤ)|+32*(R:ℤ)+2 ≤ (F:ℤ)) ∧
      (∀ y ∈ E, ¬ (0 ≤ y 0+shift 0 ∧ y 0+shift 0 < (d:ℤ) ∧
        0 ≤ y 1+shift 1 ∧ y 1+shift 1 < (u:ℤ))) := by
  by_cases hab : a.re ≤ b.re ∧ a.im ≤ b.im
  · have hdiff₁ := max_eq_right (sub_nonneg.mpr hab.1)
    have hdiff₂ := max_eq_right (sub_nonneg.mpr hab.2)
    rw [hdiff₁] at hx hdu
    rw [hdiff₂] at hy huu
    let shift : Sweep.Site := fun i =>
      if i = 0 then centered r a.re b.re d else centered r a.im b.im u
    refine ⟨shift,?_,?_⟩
    · intro z hz
      obtain ⟨x,hxB,hclose⟩ := neighbour hz
      obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := mem_rectangle.mp (hB x hxB)
      have hxy (i : Fin 2) : |(z i : ℝ)-(2*r)*coord i (location r x)| ≤ 1 := by
        rw [← coord_location hr x i]
        exact_mod_cast hclose i
      exact ⟨by simpa [shift,coord] using centered_inside hr h₁ h₃ (hxy 0) hx,
        by simpa [shift,coord] using centered_inside hr h₂ h₄ (hxy 1) hy⟩
    · intro y he ⟨h₁,h₂,h₃,h₄⟩
      simp [shift] at h₁ h₂ h₃ h₄
      let x := location r y
      have hre := centered_outside hr (by simpa [coord,x] using coord_location hr y 0)
        h₁ h₂ hdu
      have him := centered_outside hr (by simpa [coord,x] using coord_location hr y 1)
        h₃ h₄ huu
      let w : ℂ := ⟨max a.re (min b.re x.re), max a.im (min b.im x.im)⟩
      have hw : w ∈ Light.Plane.rectangle a b := mem_rectangle.mpr
        ⟨⟨le_max_left _ _,le_max_left _ _⟩,max_le hab.1 (min_le_left _ _),
          max_le hab.2 (min_le_left _ _)⟩
      have h : dist x w ≤ δ/2 := by
        rw [dist_eq_norm]
        refine (Complex.norm_le_abs_re_add_abs_im (x-w)).trans ?_
        have hxr := clamp_dist hab.1 (by positivity) hre.1 hre.2
        have hxi := clamp_dist hab.2 (by positivity) him.1 him.2
        simp only [Complex.sub_re, Complex.sub_im]
        change |x.re-max a.re (min b.re x.re)|+|x.im-max a.im (min b.im x.im)| ≤ δ/2
        linarith only [hxr,hxi]
      have := hE y he w hw
      linarith only [h,this,hδ]
  · let N := ∑ y ∈ E, (y 0).natAbs
    refine ⟨fun _ => -(N:ℤ)-1, ?_, ?_⟩
    · intro z hz
      obtain ⟨x,hxB,_⟩ := neighbour hz
      obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := mem_rectangle.mp (hB x hxB)
      exact (hab ⟨h₁.trans h₃,h₂.trans h₄⟩).elim
    · intro y he hwin
      have hN : (y 0).natAbs ≤ N := Finset.single_le_sum (f := fun x : Sweep.Site => (x 0).natAbs)
        (fun _ _ => Nat.zero_le _) he
      have hN' : ((y 0).natAbs : ℤ) ≤ N := by exact_mod_cast hN
      have hy : y 0 ≤ ((y 0).natAbs : ℤ) := Int.le_natAbs
      dsimp at hwin
      omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Average.Defect
