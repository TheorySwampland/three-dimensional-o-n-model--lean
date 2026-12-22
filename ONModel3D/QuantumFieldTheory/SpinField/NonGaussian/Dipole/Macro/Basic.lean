module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Kernel.Axis
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Exchange.Result
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Switch.Limit

/-! Movement of the two ordinary legs in the mixed correlation of
`switch/visit/macro.md`. Each reflected copy can be summed independently
in an enlarged cube because every Fourier coefficient is nonnegative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Macro

open MeasureTheory StatisticalMechanics.PhaseDiagram
open QFTInfra.LatticeMaximalCorrelation (signedPermutation signedPermutation_isometry)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {r R : ℕ}

def block (ν : ProbabilityMeasure (SpinConfiguration 2)) (R : ℕ) (x y : Site) : ℝ :=
  ∑ i ∈ box R, ∑ j ∈ box R, mixed ν x y i j

theorem nonneg (hν : IsFreeBoundaryState betaChi ν) (x y i j : Site) :
    0 ≤ mixed ν x y i j := by
  have h := corr_nonneg hν
    (XY.evaluation x ^ 2 / XY.evaluation y ^ 2 * (XY.evaluation i / XY.evaluation j))
  simpa only [corr, ContinuousMonoidHom.mul_apply, Bridge.Switch.charge_div_apply,
    ContinuousMonoidHom.pow_apply, Bridge.Switch.evaluation_apply, mixed] using h

theorem sum_reindex_le {f : Site → ℝ} (hf : ∀ x, 0 ≤ f x) {g : Site → Site}
    (hg : Function.Injective g) (hs : ∀ x ∈ box r, g x ∈ box R) :
    (∑ x ∈ box r, f (g x)) ≤ ∑ x ∈ box R, f x := by
  rw [← Finset.sum_image (f := f) hg.injOn]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hs)
    (fun x _ _ => hf x)

theorem sum_le (hν : IsFreeBoundaryState betaChi ν) (x y : Site)
    {g h : Site → Site} (hg : Function.Injective g) (hs : ∀ z ∈ box r, g z ∈ box R)
    (hh : Function.Injective h) (ht : ∀ z ∈ box r, h z ∈ box R) :
    (∑ i ∈ box r, ∑ j ∈ box r, mixed ν x y (g i) (h j)) ≤ block ν R x y := by
  refine (Finset.sum_le_sum fun i _ =>
    sum_reindex_le (nonneg hν x y (g i)) hh ht).trans ?_
  exact sum_reindex_le (f := fun u => ∑ j ∈ box R, mixed ν x y u j)
    (fun u => Finset.sum_nonneg (fun j _ => nonneg hν x y u j)) hg hs

theorem transform (g : Site → Site)
    (hg : MeasurePreserving (fun σ : SpinConfiguration 2 => σ ∘ g) ν.toMeasure ν.toMeasure)
    (x y i j : Site) : mixed ν (g x) (g y) (g i) (g j) = mixed ν x y i j := by
  have hc (u : Site) : Continuous (fun σ : SpinConfiguration 2 => XY.point (σ u)) :=
    XY.point.continuous.comp (continuous_apply u)
  have h := XY.continuous_re.comp
    ((((hc x).pow 2).div' ((hc y).pow 2)).mul ((hc i).div' (hc j)))
  have he := integral_map hg.aemeasurable h.aestronglyMeasurable
  rw [hg.map_eq] at he
  exact he.symm

theorem translate_block (hν : IsFreeBoundaryState betaChi ν) (r : ℕ) (x y : Site) :
    (∑ i ∈ box r, ∑ j ∈ box r, mixed ν x (x + y) (x + i) (x + j)) = block ν r 0 y := by
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simpa only [add_zero] using
    transform (x + ·) ((Threshold.reflected hν).1.stationary x) 0 y i j

theorem recenter (hν : IsFreeBoundaryState betaChi ν) {x y : Site}
    (hs : ∀ z ∈ box r, x + z ∈ box R) : block ν r 0 (y - x) ≤ block ν R x y := by
  rw [← translate_block hν r x (y-x), add_sub_cancel]
  exact sum_le hν x y (add_right_injective x) hs (add_right_injective x) hs

theorem cubic (hν : IsFreeBoundaryState betaChi ν) (π : Equiv.Perm (Fin 3))
    (ε : Fin 3 → ℤ) (hε : ∀ i, ε i = 1 ∨ ε i = -1) (r : ℕ) (y : Site) :
    block ν r 0 y ≤ block ν r 0 (signedPermutation π ε y) := by
  let g := signedPermutation π ε
  have he : g 0 = 0 := by ext; simp [g, signedPermutation]
  have hi := signedPermutation_isometry π ε hε
  have hs (z : Site) (hz : z ∈ box r) : g z ∈ box r := by
    rw [Critical.mem_box_norm, ← dist_zero_right, ← he]
    exact (hi.dist_eq z 0).trans_le (by simpa using Critical.mem_box_norm.mp hz)
  refine le_trans ?_ (sum_le hν 0 (g y) hi.injective hs hi.injective hs)
  apply le_of_eq
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h := transform g ((Threshold.reflected hν).1.cubic π ε hε) 0 y i j
  rw [he] at h
  exact h.symm

/-- The four terms use the same reflection of the two ordinary sites. -/
def panel (ν : ProbabilityMeasure (SpinConfiguration 2)) (T : Site → Site)
    (y i j : Site) : ℝ :=
  mixed ν 0 y i j + mixed ν 0 y (T i) j +
    (mixed ν 0 y i (T j) + mixed ν 0 y (T i) (T j))

theorem step (hν : IsFreeBoundaryState betaChi ν) {T : Site → Site} (y : Site)
    (ht : Function.Injective T) (hr : r ≤ R) (hs : ∀ z ∈ box r, T z ∈ box R)
    (h : ∀ i j, panel ν T (T y) i j ≤ panel ν T y i j) :
    block ν r 0 (T y) ≤ 4 * block ν R 0 y := by
  have hi : ∀ z ∈ box r, id z ∈ box R := fun _ hz => Critical.Cut.box_subset hr hz
  have ho (i j) : mixed ν 0 (T y) i j ≤ panel ν T y i j :=
    (le_add_of_le_of_nonneg (le_add_of_nonneg_right (nonneg hν _ _ _ _))
      (add_nonneg (nonneg hν _ _ _ _) (nonneg hν _ _ _ _))).trans (h i j)
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ho i j).trans ?_
  simp only [panel, Finset.sum_add_distrib]
  refine (add_le_add (add_le_add (sum_le hν 0 y Function.injective_id hi Function.injective_id hi)
    (sum_le hν 0 y ht hs Function.injective_id hi))
    (add_le_add (sum_le hν 0 y Function.injective_id hi ht hs)
      (sum_le hν 0 y ht hs ht hs))).trans_eq ?_
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Macro
end
