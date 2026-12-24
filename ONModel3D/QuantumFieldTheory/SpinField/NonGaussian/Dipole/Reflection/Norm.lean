module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Reflection.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Macro.Average
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Window.Point

/-! The reflected norm of a double charge with one magnetic leg.
Both orientations of the plane and both parities of the separation
are allowed. The estimate is uniform over subsets of the window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Reflection

open MeasureTheory StatisticalMechanics.PhaseDiagram
open QFTInfra.LatticeMaximalCorrelation (Normal axisReflection signedPermutation)

variable {β : ℝ} [IsBoundaryPhase β] {ν : ProbabilityMeasure (SpinConfiguration 2)} {r : ℕ}

private theorem displacement (i : Fin 3) (k : ℤ) (x : Site) :
    (Normal.axis i).mirror k x - x = Pi.single i (k - 2*x i) := by
  rw [Normal.axis_mirror]
  funext j
  by_cases h : j = i
  · subst j
    simp [axisReflection]
    ring
  · simp [axisReflection,h]

theorem mirror_single (hν : IsFreeBoundaryState β ν) (i : Fin 3) (k : ℤ) (x : Site) :
    mirrorPair ν i k (single x) = Threshold.axial ν (k-2*x i).natAbs := by
  rw [mirrorPair, realPair_comm]
  change realPair ν (single ((Normal.axis i).mirror k x)) (single x) = _
  rw [pair_single hν, displacement, ← Threshold.axial_eq hν i, Int.natCast_natAbs]
  rcases le_total 0 (k-2*x i) with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, Pi.single_neg]
    exact (Threshold.twoPoint_neg hν _).symm

private theorem site_block (hν : IsFreeBoundaryState β ν) (i : Fin 3) (t : ℤ)
    (r : ℕ) :
    Macro.block ν r 0 (Pi.single i t) ≤ Macro.block ν r 0 (Pi.single 0 (t.natAbs : ℤ)) := by
  let s : ℤ := if 0 ≤ t then 1 else -1
  have hs : s*t = (t.natAbs : ℤ) := by
    rw [Int.natCast_natAbs]
    unfold s
    split
    · rename_i h; rw [abs_of_nonneg h, one_mul]
    · rename_i h; rw [abs_of_neg (lt_of_not_ge h), neg_one_mul]
  have he : signedPermutation (Equiv.swap 0 i) (fun _ => s) (Pi.single i t) =
      Pi.single 0 (t.natAbs : ℤ) := by
    funext j
    simp only [signedPermutation]
    by_cases h : j = 0
    · simpa only [h, Equiv.swap_apply_left, Pi.single_eq_same] using hs
    have hj : Equiv.swap 0 i j ≠ i :=
      fun e => h ((Equiv.swap 0 i).injective (e.trans (Equiv.swap_apply_left 0 i).symm))
    rw [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne h, mul_zero]
  rw [← he]
  exact Macro.cubic hν _ _ (by intro j; unfold s; split <;> simp) _ _

private theorem reindex {f : Site → ℝ}
    (hf : ∀ z, 0 ≤ f z) {D : Finset Site} {g : Site → Site} (hg : Function.Injective g)
    (h : ∀ u ∈ D, g u ∈ box r) : (∑ u ∈ D, f (g u)) ≤ ∑ u ∈ box r, f u := by
  rw [← Finset.sum_image (f := f) hg.injOn]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr h)
    (fun u _ _ => hf u)

private theorem window_le (hν : IsFreeBoundaryState β ν) (x y : Site)
    {D E : Finset Site} {T : Site → Site} (hT : Function.Injective T)
    (hD : ∀ u ∈ D, u-x ∈ box r) (hE : ∀ v ∈ E, T v-x ∈ box r) :
    (∑ u ∈ D, ∑ v ∈ E, mixed ν x y (T v) u) ≤ Macro.block ν r 0 (y-x) := by
  have he (v u : Site) :
      mixed ν x y (T v) u = mixed ν 0 (y-x) (T v-x) (u-x) := by
    simpa only [add_zero,add_sub_cancel] using
      Macro.transform (x + ·) ((Threshold.reflected hν).1.stationary x)
        0 (y-x) (T v-x) (u-x)
  simp_rw [he]
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum fun v _ =>
    reindex (Macro.nonneg hν 0 (y-x) (T v-x)) (g := fun u => u-x) sub_left_injective hD).trans ?_
  exact reindex (f := fun z => ∑ u ∈ box r, mixed ν 0 (y-x) z u)
    (fun z => Finset.sum_nonneg fun u _ => Macro.nonneg hν _ _ _ _)
    (g := fun v => T v-x) (fun _ _ h => hT (sub_left_injective h)) hE

theorem mirror_dressed_le (hν : IsFreeBoundaryState β ν) (i : Fin 3) (k : ℤ)
    (x : Site) {D : Finset Site} (hD : ∀ u ∈ D, u-x ∈ box r) :
    let l := (k-2*x i).natAbs
    mirrorPair ν i k (dressed x D) ≤
      Macro.averageConstant * Charge.variance ν (r+6*l) * harmonic ν l := by
  intro l
  let T := (Normal.axis i).mirror k
  have ht := ((Normal.axis i).mirror_isometry k)
  have hm (u : Site) (hu : u ∈ D) : T u - x ∈ box (r+l) := by
    rw [Critical.mem_box_norm, ← dist_eq_norm, Nat.cast_add]
    refine (dist_triangle _ (T x) _).trans ?_
    rw [ht.dist_eq, dist_comm (T x), Normal.dist_mirror, Normal.axis_ht]
    have hl : |(k : ℝ) - ↑(2*x i)| = l := by
      unfold l
      rw [← Int.cast_sub, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    rw [hl, dist_eq_norm]
    exact add_le_add (Critical.mem_box_norm.mp (hD u hu)) le_rfl
  rw [mirror_dressed]
  refine (window_le hν x (T x) ht.injective
    (fun u hu => Critical.Cut.box_subset (Nat.le_add_right r l) (hD u hu)) hm).trans ?_
  rw [displacement]
  refine (site_block hν i (k-2*x i) _).trans ?_
  rw [show r+6*l = r+l+5*l by omega]
  exact Macro.axis_average hν (r+l) l

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Reflection
end
