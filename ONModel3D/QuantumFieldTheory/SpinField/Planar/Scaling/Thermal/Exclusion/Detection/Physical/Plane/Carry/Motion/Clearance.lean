module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Carry.Motion.Continue
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Carry.Motion.Index
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Clear.Geometry

/-! The angular test avoids a neighborhood of each point along
the two motions. Clearance is local in the pair of heights. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn.Flux.Axis

open Filter MeasureTheory StatisticalMechanics Critical Uniqueness QFTInfra.Foundation
open Wall.Separation Wall.Separation.Patch
open Wall.Separation.Patch.Analytic
open Stress.Fixed renaming Observable → Probe
open Recovery (location)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {u : ℕ → ℕ} {Q : FieldLaw 2} {t w s a b r : ℝ} {x : Point 2}
    {L : Ultrafilter (ℕ × ℕ)} {U : Ultrafilter ℕ}

private theorem vertical_gap (x : Point 2) (a : ℝ) :
    |x 2 - a| ≤ dist x (Density.height a) := by
  simpa [Density.height,QFTInfra.CFT.axis,Real.dist_eq] using
    dist_le_pi_dist x (Density.height a) 2

private theorem lateral_gap (x : Point 2) (a : ℝ) (j : Fin 3) (hj : j ≠ 2) :
    |x j| ≤ dist x (Density.height a) := by
  simpa [Density.height,QFTInfra.CFT.axis,Real.dist_eq,Pi.single_eq_of_ne hj] using
    dist_le_pi_dist x (Density.height a) j

private theorem transverse (hx : x ∈ openWall t w) (hr : r ≤ w/2) (ht : r ≤ t/8)
    (ha : -(t/4) < a) : r ≤ dist x (Density.height a) := by
  rcases hx.2.2 with h|h|h
  · by_cases hu : a ≤ 3*t/8
    · have hm := norm_sub_norm_le x (Density.height a)
      rw [Density.height_norm,← dist_eq_norm] at hm
      have hh : |a| ≤ 3*t/8 := abs_le.mpr ⟨by linarith,hu⟩
      linarith only [hm,hh,ht,hx.1]
    exact le_trans (by linarith [neg_le_abs (x 2 - a)]) (vertical_gap x a)
  · exact (hr.trans h.le).trans (lateral_gap x a 0 (by decide))
  exact (hr.trans h.le).trans (lateral_gap x a 1 (by decide))

theorem wall_gap (h : Realizes ν S p u Q) (ht : 0 < t) (hw : 0 < w)
    (ha : t < a) (hb : b ∈ channel t) (s : ℝ) :
    ∃ r > (0:ℝ), r ≤ 1 ∧ 100*r ≤ dist (Density.height a) (Density.height b) ∧
      ∀ᶠ n in atTop, ∀ x ∈ wall h t w s n ∪ Collar.table h (openWall t w) n,
        100*r ≤ dist (Parallel.scale (u n) x) (Density.height a) ∧
        100*r ≤ dist (Parallel.scale (u n) x) (Density.height b) := by
  have h₁ : -(t/4) < b := hb.1
  have h₂ : b < t := hb.2
  have h₃ : |b| < t := abs_lt.mpr ⟨by linarith,h₂⟩
  let r := min 1 (min (w/200) (min (t/800) (min ((a-t)/200) ((t-|b|)/200))))
  have hr : 0 < r := by
    unfold r
    have := sub_pos.mpr ha
    have := sub_pos.mpr h₃
    positivity
  have h₀ : r ≤ 1 ∧ r ≤ w/200 ∧ r ≤ t/800 ∧ r ≤ (a-t)/200 ∧ r ≤ (t-|b|)/200 := by
    simp only [← le_min_iff]
    exact le_rfl
  refine ⟨r,hr,h₀.1,?_,?_⟩
  · rw [Density.height_dist]
    exact le_trans (by linarith [h₀.2.2.2.1]) (le_abs_self _)
  have hl := level_limit h ht
  filter_upwards [hl.eventually_const_le (show |b|+100*r < t by linarith [h₀.2.2.2.2]),
    hl.eventually_le_const (show t < a-100*r by linarith [h₀.2.2.2.1])] with n hn hn' y hy
  have he : Parallel.scale (u n) y = location (Window.mesh h n) y := by
    funext i
    exact div_eq_inv_mul _ _
  rw [he]
  let z := location (Window.mesh h n) y
  rcases hy with hw' | ho
  · have hl' : |b|+100*r ≤ ‖z‖ ∧ z 2 ≤ a-100*r := by
      rcases hw' with h₄|h₄
      · have hz : ‖z‖ = _ := (rim_norm h h₄).1
        exact ⟨hn.trans_eq hz.symm,(le_abs_self _).trans
          ((norm_le_pi_norm z 2).trans (hz.trans_le hn'))⟩
      have hz : z 2 = (Window.mesh h n).val * (level t u n : ℝ) := by
        simp [z,location,(mem_face.mp h₄).1]
      exact ⟨(hn.trans_eq hz.symm).trans ((le_abs_self _).trans (norm_le_pi_norm z 2)),
        hz.trans_le hn'⟩
    refine ⟨le_trans ?_ (vertical_gap z a),?_⟩
    · linarith only [hl'.2,neg_le_abs (z 2-a)]
    have hm := norm_sub_norm_le z (Density.height b)
    rw [Density.height_norm,← dist_eq_norm] at hm
    exact le_trans (by linarith only [hl'.1]) hm
  have hwr : 100*r ≤ w/2 := by linarith only [h₀.2.1]
  have htr : 100*r ≤ t/8 := by linarith only [h₀.2.2.1]
  exact ⟨transverse (x := z) ho hwr htr (by linarith),transverse (x := z) ho hwr htr h₁⟩

theorem free_path (h : Realizes ν S p u Q) (ht : 0 < t) (hw : 0 < w)
    (hl : (L : Filter (ℕ × ℕ)) ≤ atTop.curry (U : Filter ℕ)) (hu : (U : Filter ℕ) ≤ atTop)
    {W : ℕ × ℕ → Probe} {O : ℕ → Set Site}
    (ho : ∀ᶠ n in atTop, O n ⊆ wall h t w s n ∪ Collar.table h (openWall t w) n)
    (hd : ∀ i, DependsOn (W i) (O i.2)) (a : ℝ) (ha : t < a) (b : ℝ) (hb : b ∈ channel t) :
    Clear (line L : Filter ℕ) (u ∘ index) (W ∘ Nat.unpair) a b := by
  obtain ⟨r,hr,hr',hg,hg'⟩ := wall_gap h ht hw ha hb s
  refine ⟨r,hr,hr',hg,?_⟩
  apply recover hl hu (F := fun n i => DependsOn (W i)
    {y | 100*r ≤ dist (Parallel.scale (u n) y) (Density.height a) ∧
      100*r ≤ dist (Parallel.scale (u n) y) (Density.height b)})
  filter_upwards [(mesh_top hl hu).eventually (ho.and hg')] with i hi
  exact (hd i).mono fun y hy => hi.2 y (hi.1 hy)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Turn.Flux.Axis
end
