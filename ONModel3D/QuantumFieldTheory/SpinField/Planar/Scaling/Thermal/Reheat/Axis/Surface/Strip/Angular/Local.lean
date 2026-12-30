module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Flat
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Angular.Ratio.Local

/-! A change of the marked bottom record only affects its incident
bonds. This gives locality of the full thermal matrix ratio. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Angular

open Equator.Loop.Time
open Light.Slab
open Light.Slab.Angular
open UniqueCFT.Entropy Matrix
open Equator.Plane (Bit)
open Equator.Plane.Bridge (Row)
open Light.Slab.Chess (ratio)
open scoped Classical

variable (β : Length.Band) {n : ℕ} {b d : ℕ+}

private abbrev sectionHalf (u : Flat.Layer n b d) : ℝ :=
  Kernel.half (B := Flat.Section b d) (β : ℝ) (canonical n) (· + (1, 0)) (· + (0, 1)) u

private abbrev sectionVertical (u v : Flat.Layer n b d) : ℝ :=
  Kernel.vertical (β : ℝ) (canonical n) u v

private theorem sectionHalf_pos (u : Flat.Layer n b d) : 0 < sectionHalf β u := by
  exact Finset.prod_pos fun _ _ => mul_pos (Real.exp_pos _) (Real.exp_pos _)

private theorem layer_quotient (u w v : Flat.Layer n b d) :
    Strip.Flat.layer β n b d w v / Strip.Flat.layer β n b d u v =
      (↑((sectionHalf β w / sectionHalf β u) * (sectionVertical β w v / sectionVertical β u v)) : ℂ) := by
  simp only [Strip.Flat.layer, Kernel.complexTransfer, Matrix.map_apply, Kernel.transfer, ← Complex.ofReal_div]
  apply congrArg Complex.ofReal
  let _ : DecidableEq (Flat.Section b d) := fun _ _ => Classical.propDecidable _
  have hc : (Fintype.card (Flat.Layer n b d) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [mul_div_mul_left _ _ (inv_ne_zero hc), mul_div_mul_right _ _ (sectionHalf_pos β v).ne',
    mul_div_mul_comm]

/-- A transfer ratio for rewriting a set of sites depends only on the
bottom records in its one-step neighborhood and the top records on the set. -/
theorem layer_quotient_local {A : Finset (Flat.Section b d)} {u u' w w' v v' : Flat.Layer n b d}
    (hu : ∀ i ∈ periodNeighbourhood A, u i = u' i)
    (hw : ∀ i ∈ periodNeighbourhood A, w i = w' i)
    (hv : ∀ i ∈ A, v i = v' i)
    (hoff : ∀ i ∉ A, w i = u i) (hoff' : ∀ i ∉ A, w' i = u' i) :
    Strip.Flat.layer β n b d w v / Strip.Flat.layer β n b d u v =
      Strip.Flat.layer β n b d w' v' / Strip.Flat.layer β n b d u' v' := by
  rw [layer_quotient, layer_quotient]
  apply congrArg Complex.ofReal
  apply congrArg₂ (· * ·)
  · have hbond (j : Fin 2) (i : Flat.Section b d) :
        Kernel.bond ((β : ℝ) / 2) (canonical n (w i)) (canonical n (w (i + sectionStep b d j))) /
          Kernel.bond ((β : ℝ) / 2) (canonical n (u i)) (canonical n (u (i + sectionStep b d j))) =
        Kernel.bond ((β : ℝ) / 2) (canonical n (w' i)) (canonical n (w' (i + sectionStep b d j))) /
          Kernel.bond ((β : ℝ) / 2) (canonical n (u' i)) (canonical n (u' (i + sectionStep b d j))) := by
      by_cases h : i ∈ A ∨ i + sectionStep b d j ∈ A
      · have hi : i ∈ periodNeighbourhood A := mem_periodNeighbourhood.mpr
          (h.imp_right fun hi => ⟨j, .inr hi⟩)
        have hj : i + sectionStep b d j ∈ periodNeighbourhood A :=
          mem_periodNeighbourhood.mpr (h.elim (fun hi => .inr ⟨j, .inl (by rwa [add_sub_cancel_right])⟩)
            Or.inl)
        rw [hu i hi, hu _ hj, hw i hi, hw _ hj]
      · push Not at h
        rw [hoff i h.1, hoff _ h.2, hoff' i h.1, hoff' _ h.2]
        exact (div_self (Real.exp_pos _).ne').trans (div_self (Real.exp_pos _).ne').symm
    simp only [sectionHalf, Kernel.half, ← Finset.prod_div_distrib, mul_div_mul_comm]
    exact Finset.prod_congr rfl fun i _ => congrArg₂ (· * ·) (hbond 0 i) (hbond 1 i)
  · simp only [sectionVertical, Kernel.vertical, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ A
    · have hN := subset_periodNeighbourhood A hi
      rw [hu i hN, hw i hN, hv i hi]
    · rw [hoff i hi, hoff' i hi]
      exact (div_self (Real.exp_pos _).ne').trans (div_self (Real.exp_pos _).ne').symm

variable {s : Finset Bit} (q : Sweep.Site → Flat.Section b d) (hfit : ∀ j ∈ s, j.2 < n)

private theorem ratio_matrixPeriod_sum (M : Matrix (Row s) (Row s) ℂ) (u v : Flat.Layer n b d) :
    ratio (Strip.Flat.layer β n b d) (matrixPeriod q hfit M) u v =
      ∑ x, ∑ y, M x y * (if hitPeriod q hfit x u then
        Strip.Flat.layer β n b d (writePeriod q y u) v / Strip.Flat.layer β n b d u v else 0) := by
  have he (x y : Row s) :
      (unitPeriod q hfit x y * Strip.Flat.layer β n b d) u v =
        if hitPeriod q hfit x u then Strip.Flat.layer β n b d (writePeriod q y u) v else 0 :=
    unitPeriod_mulVec q hfit x y (fun w => Strip.Flat.layer β n b d w v) u
  simp only [ratio, matrixPeriod, Finset.sum_mul, smul_mul_assoc, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Finset.sum_div, mul_div_assoc, he, ite_div, zero_div]

/-- The ratio of a local insertion reads only the bottom neighborhood of
its support and the top sites directly above its support. -/
theorem ratio_matrixPeriod_local (M : Matrix (Row s) (Row s) ℂ)
    {u u' v v' : Flat.Layer n b d}
    (hu : ∀ i ∈ periodNeighbourhood ((s.image Prod.fst).image q), u i = u' i)
    (hv : ∀ i ∈ (s.image Prod.fst).image q, v i = v' i) :
    ratio (Strip.Flat.layer β n b d) (matrixPeriod q hfit M) u v =
      ratio (Strip.Flat.layer β n b d) (matrixPeriod q hfit M) u' v' := by
  let A := (s.image Prod.fst).image q
  have hread : periodRead q hfit u = periodRead q hfit u' := by
    funext j
    have hj : q j.val.1 ∈ A := Finset.mem_image_of_mem q (Finset.mem_image_of_mem _ j.prop)
    exact congrFun (hu (q j.val.1) (subset_periodNeighbourhood A hj)) _
  rw [ratio_matrixPeriod_sum, ratio_matrixPeriod_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  simp only [hitPeriod_iff_read, hread]
  split
  · apply congrArg (M x y * ·)
    refine layer_quotient_local β (A := A) hu ?_ hv ?_ ?_
    · intro i hi
      funext k
      by_cases h : ∃ j : ↥s, q j.val.1 = i ∧ j.val.2 = k.val
      · simp only [writePeriod, dite_eq_left h]
      · simpa only [writePeriod, dite_eq_right h] using congrFun (hu i hi) k
    · exact fun i hi => writePeriod_off q y u i
        (fun z hz he => hi (Finset.mem_image.mpr ⟨z, hz, he⟩))
    · exact fun i hi => writePeriod_off q y u' i
        (fun z hz he => hi (Finset.mem_image.mpr ⟨z, hz, he⟩))
  · rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Angular
end
