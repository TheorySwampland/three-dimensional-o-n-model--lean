module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Mesh.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Mesh.Pair
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Geometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two net readings on the same enclosing free cube

The earlier net requires at most twice the current support radius.
Its inverse cubic volume costs at most a factor eight.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh

open Critical Filter MeasureTheory Real
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {U : Network}
    {h : ℕ → ℝ} {A C K q : ℝ} {n r k : ℕ}

variable {m : ℕ}

theorem Adjacent.local_compare (ha : Adjacent h n m) (hA : 0 ≤ A)
    (hK : 0 ≤ K) (hq : 0 ≤ q) :
    K * (length h n)⁻¹ ^ 3 * depth A (h n) ^ q ≤
      8 * (K * (length h m)⁻¹ ^ 3 * depth A (h m) ^ q) := by
  have hℓ : 0 < length h n := mul_pos (Nat.cast_pos.mpr ha.positive)
    (ha.fine.trans_le ha.decrease)
  have hℓ' : 0 < length h m := mul_pos (Nat.cast_pos.mpr (ha.positive.trans_le ha.le)) ha.fine
  have he : (length h n)⁻¹ ≤ 2 * (length h m)⁻¹ := by
    rw [← div_eq_mul_inv, inv_le_iff_one_le_mul₀ hℓ, div_mul_eq_mul_div, one_le_div hℓ']
    exact ha.length_right
  have ht : 0 ≤ depth A (h n) :=
    zero_le_one.trans (depth_one hA (ha.fine.trans_le ha.decrease) ha.coarse)
  refine (mul_le_mul (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) he 3) hK)
      (Real.rpow_le_rpow ht (ha.depth_le hA) hq)
      (Real.rpow_nonneg ht _) (by positivity)).trans_eq ?_
  ring

/-- All inputs needed at the starting radius of the transfer. -/
theorem Adjacent.difference (ha : Adjacent h n m) (hA : 0 ≤ A)
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hq : 0 ≤ q)
    (hn : Local ν (sample U h A n) (reportRadius h C A n)
      (K * (length h n)⁻¹ ^ 3 * depth A (h n) ^ q))
    (hm : Local ν (sample U h A m) (reportRadius h C A m)
      (K * (length h m)⁻¹ ^ 3 * depth A (h m) ^ q))
    (hr : 2 * reportRadius h C A m ≤ r) (hr' : 0 < r) (p : Part) :
    let X := probe U h A p m - probe U h A p n
    Measurable X ∧ MemLp X 2 ν.toMeasure ∧ DependsOn X (box r : Set Site) ∧
      prediction X r ≤ 18 * K * (length h m)⁻¹ ^ 3 * depth A (h m) ^ q := by
  have hnr := (ha.radius_le hA hC).trans hr
  have hmr : reportRadius h C A m ≤ r := by omega
  refine ⟨(hm.probe_measurable p).sub (hn.probe_measurable p),
    (hm.probe_memLp p).sub (hn.probe_memLp p), ?_, ?_⟩
  · intro σ τ he
    exact congrArg₂ (· - ·)
      ((hm.probe_support p).mono (Finset.coe_subset.mpr (Cut.box_subset hmr)) he)
      ((hn.probe_support p).mono (Finset.coe_subset.mpr (Cut.box_subset hnr)) he)
  · refine (prediction_sub_le_of_integrable hr' (hm.probe_measurable p)
      (hn.probe_measurable p) (hm.probe_free p hmr).1 (hn.probe_free p hnr).1).trans ?_
    linarith only [ha.local_compare hA hK hq, hm.probe_prediction p hmr hr',
      hn.probe_prediction p hnr hr']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh
end
