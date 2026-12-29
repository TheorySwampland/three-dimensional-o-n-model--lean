module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Region

/-! Put the two distinguished points first and attach one cube
to each stress center. The final configuration determines all radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Parallel

open QFTInfra.Foundation
open Delete.Exterior.Packing (radius radius_pos radius_le gap_le_one)

variable {m : ℕ} {S : Finset (Point 2)} {r t : ℝ} {o v : Point 2}

def join {α : Type*} (x y : α) (f : Fin m → α) : Fin (m+2) → α :=
  Fin.cons x (Fin.cons y f)

def location (e : Fin m ≃ ↥S) (o v : Point 2) (r t : ℝ) : Fin (m+2) → Point 2 :=
  join (travel o r t 0) v (fun i => travel o r t (e i).val)

def aperture (e : Fin m ≃ ↥S) (r : ℝ) : Fin (m+2) → ℝ :=
  join (r/100) (r/100) (fun i => r/100 * radius S (e i).val)

private theorem radius_unit {E : Type*} [NormedAddCommGroup E] (B : Finset E) (y : E) :
    radius B y ≤ 1 := gap_le_one ..

theorem aperture_bound (hr : 0 < r) (e : Fin m ≃ ↥S) (i : Fin (m+2)) :
    0 < aperture e r i ∧ aperture e r i ≤ r/100 := by
  cases i using Fin.cases with
  | zero => exact ⟨by change 0 < r/100; positivity,le_rfl⟩
  | succ i =>
    cases i using Fin.cases with
    | zero => exact ⟨by change 0 < r/100; positivity,le_rfl⟩
    | succ i =>
      have ha : 0 < r/100 := by positivity
      simp only [aperture,join,Fin.cons_succ]
      exact ⟨mul_pos ha (radius_pos S (e i).val),
        mul_le_of_le_one_right ha.le (radius_unit S (e i).val)⟩

private theorem separated_aux (hr : 0 < r) (e : Fin m ≃ ↥S)
    (hl : ∀ y z, r/2 * dist y z ≤ dist (travel o r t y) (travel o r t z)) :
    Pairwise fun i j : Fin m =>
      10 * (r/100 * radius S (e i).val + r/100 * radius S (e j).val) <
        dist (travel o r t (e i).val) (travel o r t (e j).val) := by
  intro i j hij
  have he : (e i).val ≠ (e j).val := fun h => hij (e.injective (Subtype.ext h))
  have h₁ := radius_le (e j).property he.symm
  have h₂ := radius_le (e i).property he
  rw [dist_comm] at h₂
  have ha := dist_pos.mpr he
  refine lt_of_lt_of_le ?_ (hl _ _)
  linarith only [mul_le_mul_of_nonneg_left h₁ hr.le,mul_le_mul_of_nonneg_left h₂ hr.le,
    mul_pos hr ha]

theorem separated (hr : 0 < r) (ht : |t| ≤ r) (e : Fin m ≃ ↥S)
    (hs : ∀ y ∈ S, y ∈ shell) (hv : 100*r ≤ dist o v)
    (hl : ∀ y z, r/2 * dist y z ≤ dist (travel o r t y) (travel o r t z)) :
    Pairwise fun i j => 10 * (aperture e r i + aperture e r j) <
      dist (location e o v r t i) (location e o v r t j) := by
  have far (y : Point 2) (hy : ‖y‖ ≤ 75) : 20*r < dist (travel o r t y) v := by
    have hh := near_origin hr ht o hy
    rw [dist_comm] at hh
    linarith only [hh,hv,hr,dist_triangle o (travel o r t y) v]
  have h₀ := far 0 (by simp)
  have h₁ (i : Fin m) := far (e i).val (hs _ (e i).property).2.le
  have h₂ (i : Fin m) : 20*r < dist (travel o r t 0) (travel o r t (e i).val) := by
    have ha := hl 0 (e i).val
    rw [dist_zero_left] at ha
    linarith only [ha,hr,mul_lt_mul_of_pos_left (hs _ (e i).property).1 hr]
  intro i j hij
  have hm : 10*(aperture e r i + aperture e r j) < 20*r := by
    linarith only [hr,(aperture_bound hr e i).2,(aperture_bound hr e j).2]
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero => exact (hij rfl).elim
    | succ j =>
      cases j using Fin.cases with
      | zero => exact hm.trans h₀
      | succ j => exact hm.trans (h₂ j)
  | succ i =>
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => rw [dist_comm]; exact hm.trans h₀
      | succ j =>
        cases j using Fin.cases with
        | zero => exact (hij rfl).elim
        | succ j => rw [dist_comm]; exact hm.trans (h₁ j)
    | succ i =>
      cases j using Fin.cases with
      | zero => rw [dist_comm]; exact hm.trans (h₂ i)
      | succ j =>
        cases j using Fin.cases with
        | zero => exact hm.trans (h₁ i)
        | succ j =>
          simp only [aperture,location,join,Fin.cons_succ]
          exact separated_aux hr e hl (i := i) (j := j) (fun he =>
            hij (congrArg (fun k : Fin m => k.succ.succ) he))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Parallel
end
