module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Interpolation.Sample

/-! Recover every requested coefficient simultaneously at one panel size
and one truncation order. Both constant terms vanish. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Interpolation

open Filter Finset Reference Meet Meet.Reading
open Ancestor.Shift.Scale (Rapid radius)
open Ancestor.Coordinate (curve)
open Window (evaluate)
open scoped Classical

variable {A X : Type} [Fintype A] [TopologicalSpace A] [DiscreteTopology A] [Nonempty A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] {D : Detector A X} {S R j : ℕ → ℕ}
    {F : Jet.Laws A X S} {a y : ℕ → ℝ} {l : Filter ℕ} {k n d : ℕ}

theorem result (ha : PositiveScale l a) (hy : PositiveScale l y) (hp : Rapid l a y)
    (h : ∀ n k B : ℕ, 3 ≤ n → n+5 ≤ k → ∀ x : ℕ → X,
      (∀ᶠ s in l, ‖x s‖ ≤ 1) →
      ∀ᶠ s in l, Sample D R F k n (y s) (j s) (radius a B s) (x s)) :
    Agrees l a j D R F := by
  intro r B M
  let n := 16*r+3
  let k := n+5
  have hs := uniform (P := fun s => Sample D R F k n (y s) (j s) (radius a B s))
    (h n k B (by unfold n; omega) le_rfl)
  have he := (eventually_all_finset (range (r+1))).mpr fun d hd =>
    payment ha hy hp (show 16*d < n by unfold n; have := mem_range.mp hd; omega) k M
  filter_upwards [hs,he,ha.pos,hy.pos] with s hs he ha' hy' d hd x hx m hm f hf
  by_cases hd' : d = 0
  · subst d
    simp only [following,again,FormalMultilinearSeries.comp_coeff_zero'',Row.zero,
      _root_.zero_apply,map_zero,sub_self,abs_zero]
    exact (pow_pos ha' _).le
  exact from_sample (k := k) hy' (Nat.pos_of_ne_zero hd') (by unfold k n; omega)
    hs (he d (mem_range_succ_iff.mpr hd)) x hx m hm f hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Interpolation
end
