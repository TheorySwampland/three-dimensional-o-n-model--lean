module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Basic.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Basic.Shrink
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Basic.Separation
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Basic.Mixed

/-! Each word in the finite family has its own tuple of displacements.
Absorb the real splitting weights into its coefficient before applying
spin reflection positivity, then pass to the limit of the finite sum. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Basic

open Filter QFTInfra.Foundation
open scoped Topology ComplexConjugate

variable {A : Spin} {α : ℝ} {K : Kernel}

private theorem weighted (hp : SpinPositive A) (l : ℕ) (w : Fin l → Word)
    (c : Fin l → ℂ) (h : ∀ i, Config 2 (w i).m)
    (hh : ∀ i, (support (emit (w i) (h i))).Nodup ∧
      ∀ x ∈ support (emit (w i) (h i)), 0 < x 0) :
    let s := ∑ i, ∑ j, conj (c i) * c j * mixed A α (w i) (w j) (h i) (h j)
    s.im = 0 ∧ 0 ≤ s.re := by
  let u := fun i => emit (w i) (h i)
  let d := fun i => c i * (weight α (h i) : ℂ)
  have he : (∑ i, ∑ j, conj (c i) * c j * mixed A α (w i) (w j) (h i) (h j)) =
      ∑ i, ∑ j, conj (d i) * d j * A (reflected (u i) + u j) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [mixed, u, d, map_mul, Complex.conj_ofReal]
    ac_rfl
  rw [he]
  exact hp l u d hh

theorem positive (hl : PairLimit A α K) (hp : SpinPositive A) : Positive K := by
  intro l w c hw
  let L := Filter.pi fun i => shrinking (w i).m
  have he (i : Fin l) : Tendsto (fun h : ∀ j, Config 2 (w j).m => h i)
      L (shrinking (w i).m) := tendsto_eval_pi (fun j => shrinking (w j).m) i
  let H := fun h : ∀ i, Config 2 (w i).m =>
    ∑ i, ∑ j, conj (c i) * c j * mixed A α (w i) (w j) (h i) (h j)
  have ht : Tendsto H L (𝓝 (∑ i, ∑ j, conj (c i) * c j * gram K (w i) (w j))) := by
    refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
    exact ((mixed_limit hl (hw i) (hw j)).comp ((he i).prodMk (he j))).const_mul _
  have hpos : ∀ᶠ h in L, (H h).im = 0 ∧ 0 ≤ (H h).re := by
    have hemit (i : Fin l) := (he i).eventually
      ((emit_nodup (hw i).1).and (emit_positive (hw i)))
    exact (eventually_all.mpr hemit).mono fun h hh => weighted hp l w c h hh
  exact ⟨tendsto_nhds_unique_of_eventuallyEq (Complex.continuous_im.tendsto _ |>.comp ht)
           tendsto_const_nhds (hpos.mono fun _ h => h.1),
    ge_of_tendsto (Complex.continuous_re.tendsto _ |>.comp ht) (hpos.mono fun _ h => h.2)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Basic
