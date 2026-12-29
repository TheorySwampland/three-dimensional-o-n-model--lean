module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Angular.Ratio.Local.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Angular.Switch.Operator
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Chess.Path.Step

/-! # Multiplication of transfer ratios with separated periodic insertions -/

public section

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Chess

/-- The second ratio factors out of the product if the first insertion
only connects bottom records with the same second ratio. -/
theorem ratio_mul_of_invariant {I : Type*} [Fintype I] (K X Y : Matrix I I ℂ)
    (hK : ∀ i j, K i j ≠ 0) (u v : I)
    (h : ∀ w, X u w ≠ 0 → ratio K Y w v = ratio K Y u v) :
    ratio K X u v * ratio K Y u v = ratio K (X * Y) u v := by
  calc
    _ = ((X * K : Matrix I I ℂ) u v * ratio K Y u v) / K u v := by
      change ((X * K : Matrix I I ℂ) u v / K u v) * ratio K Y u v = _
      rw [div_mul_eq_mul_div]
    _ = _ := by
      change _ = ((X * Y * K : Matrix I I ℂ) u v) / K u v
      rw [Matrix.mul_assoc]
      apply congrArg (· / K u v)
      rw [Matrix.mul_apply, Finset.sum_mul, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun w _ => ?_
      by_cases hw : X u w = 0
      · simp [hw]
      · rw [mul_assoc, ← h w hw, ratio, mul_div_cancel₀ _ (hK w v)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Chess

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Angular

open UniqueCFT.Entropy Matrix
open Equator.Plane (Bit)
open Equator.Plane.Bridge (Row)
open Chess
open scoped Classical

variable {n : ℕ} {b d : ℕ+} {s t : Finset Bit}
  (q : Sweep.Site → Flat.Section b d) (hfit : ∀ j ∈ s, j.2 < n)

private theorem ratio_matrixPeriod_sum (M : Matrix (Row s) (Row s) ℂ) (u v : Flat.Layer n b d) :
    ratio (Flat.layer n b d) (matrixPeriod q hfit M) u v =
      ∑ x, ∑ y, M x y * (if hitPeriod q hfit x u then
        Flat.layer n b d (writePeriod q y u) v / Flat.layer n b d u v else 0) := by
  have he (x y : Row s) :
      (unitPeriod q hfit x y * Flat.layer n b d) u v =
        if hitPeriod q hfit x u then Flat.layer n b d (writePeriod q y u) v else 0 :=
    unitPeriod_mulVec q hfit x y (fun w => Flat.layer n b d w v) u
  simp only [ratio, matrixPeriod, Finset.sum_mul, smul_mul_assoc, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Finset.sum_div, mul_div_assoc, he, ite_div, zero_div]

/-- Nonzero entries of a local insertion can only change the marked sites. -/
theorem matrixPeriod_eq_off (hq : Set.InjOn q (↑(s.image Prod.fst))) (M : Matrix (Row s) (Row s) ℂ)
    {u w : Flat.Layer n b d} (h : matrixPeriod q hfit M u w ≠ 0)
    (i : Flat.Section b d) (hi : i ∉ (s.image Prod.fst).image q) : u i = w i := by
  have he : periodRest q hfit u = periodRest q hfit w := by
    by_contra hne
    exact h (by rw [matrixPeriod_apply q hfit hq, ite_eq_right hne])
  funext k
  have hk : (i, k) ∉ periodSupport q hfit := by
    intro hp
    obtain ⟨j, hj, _⟩ := (mem_periodSupport_iff q hfit (i, k)).mp hp
    exact hi (Finset.mem_image.mpr ⟨j.val.1, Finset.mem_image_of_mem _ j.prop, hj⟩)
  exact congrFun he ⟨(i, k), hk⟩

/-- The ratio of a local insertion reads only the bottom neighborhood of
its support and the top sites directly above its support. -/
theorem ratio_matrixPeriod_local (M : Matrix (Row s) (Row s) ℂ)
    {u u' v v' : Flat.Layer n b d}
    (hu : ∀ i ∈ periodNeighbourhood ((s.image Prod.fst).image q), u i = u' i)
    (hv : ∀ i ∈ (s.image Prod.fst).image q, v i = v' i) :
    ratio (Flat.layer n b d) (matrixPeriod q hfit M) u v =
      ratio (Flat.layer n b d) (matrixPeriod q hfit M) u' v' := by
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
    refine layer_quotient_local (A := A) hu ?_ hv ?_ ?_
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

/-- The transfer ratios of two separated insertions multiply to the ratio
of their product. The same statement in reverse follows by swapping the supports. -/
theorem ratio_matrixPeriod_mul (hq : Set.InjOn q (↑(s.image Prod.fst)))
    (q' : Sweep.Site → Flat.Section b d) (hfit' : ∀ j ∈ t, j.2 < n)
    (M : Matrix (Row s) (Row s) ℂ) (N : Matrix (Row t) (Row t) ℂ)
    (h : Disjoint ((s.image Prod.fst).image q) (periodNeighbourhood ((t.image Prod.fst).image q')))
    (u v : Flat.Layer n b d) :
    ratio (Flat.layer n b d) (matrixPeriod q hfit M) u v *
        ratio (Flat.layer n b d) (matrixPeriod q' hfit' N) u v =
      ratio (Flat.layer n b d) (matrixPeriod q hfit M * matrixPeriod q' hfit' N) u v := by
  apply ratio_mul_of_invariant _ _ _ layer_entry_ne_zero u v
  intro w hw
  exact ratio_matrixPeriod_local q' hfit' N
    (fun i hi => (matrixPeriod_eq_off q hfit hq M hw i
      (fun hm => Finset.disjoint_left.mp h hm hi)).symm) (fun _ _ => rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab.Angular
end
