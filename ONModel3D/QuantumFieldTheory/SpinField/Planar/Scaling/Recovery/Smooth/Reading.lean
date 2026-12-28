module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Smooth.Dual
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Internal
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Mesh.Normalization
import ONModel3D.StatisticalMechanics.Stiffness.Stem.Tested

/-!
# From window coefficients to a magnetic test

The same scalar test works in either magnetic component. Its
support lies in the open cube and its lattice evaluation includes
the original cell volume and the supplied magnetic unit.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Smooth

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open scoped InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {ι : Type} [Fintype ι] {r : ℝ} {a : Spacing} {V : Finset Site}

namespace Cover

variable (T : Cover ι r)

def scalar (b : ι → ℝ) : RealTest := ∑ i, b i • T.test i

def window (b : ι → ℝ) (k : Fin (2 : ℕ+).val) : SpinTest 2 :=
  componentTest k (T.scalar b)

theorem scalar_apply (b : ι → ℝ) (x : Point 2) :
    T.scalar b x = ∑ i, b i * T.test i x := by
  rw [scalar, sum_apply]
  rfl

theorem window_inside (b : ι → ℝ) (k : Fin (2 : ℕ+).val) : Inside (T.window b k) := by
  let U := ⋃ i, Metric.closedBall (T.point i) r
  have hc : IsCompact U := isCompact_iUnion fun _ => isCompact_closedBall _ _
  have hs : Function.support ⇑(T.window b k) ⊆ U := by
    intro x hx
    by_contra hn
    have he (i) : T.test i x = 0 := by
      by_contra hh
      exact hn (Set.mem_iUnion.mpr ⟨i,T.support _ (subset_tsupport _ hh)⟩)
    apply hx
    rw [window,componentTest_apply,scalar_apply]
    simp only [he,mul_zero,Finset.sum_const_zero]
    exact zero_smul ℝ _
  refine ⟨HasCompactSupport.of_support_subset_isCompact hc hs,
    (closure_minimal hs hc.isClosed).trans ?_⟩
  exact Set.iUnion_subset T.inside

theorem evaluate (hS : IsRawField S) (z : Spacing → Spacing)
    (a : Spacing) (b : ι → ℝ) (k : Fin (2 : ℕ+).val) (σ : SpinConfiguration 2) :
    ((z a).val • S a σ) (T.window b k) =
      ∑ x ∈ board a, (a.val ^ 3 * (z a).val) * (T.expand a b x * (σ x).val k) := by
  have ht : HasSum (fun x => (a.val ^ 3 * (z a).val) * (T.expand a b x * (σ x).val k))
      (((z a).val • S a σ) (T.window b k)) := by
    refine ((lattice_scaled hS z a).2 σ (T.window b k)).congr_fun fun x => ?_
    rw [window,inner_componentTest,scalar_apply]
    rfl
  refine ht.unique (hasSum_sum_of_ne_finset_zero fun x hx => ?_)
  have he (i) : T.sample a i x = 0 := by
    by_contra h
    exact hx (on_board (T.supported i h))
  simp [expand,he]

theorem error_eq (hS : IsRawField S) (z : Spacing → Spacing)
    (hV : (↑V : Set Site) ⊆ location a ⁻¹' cube)
    (w : Site → ℝ) (b : ι → ℝ) (k : Fin (2 : ℕ+).val) (σ : SpinConfiguration 2) :
    (∑ x ∈ V, (a.val ^ 3 * (z a).val * w x) * (σ x).val k) -
      ((z a).val • S a σ) (T.window b k) =
      weightedSpin (board a) (fun x => a.val ^ 3 * (z a).val * T.difference a V w b x) σ k := by
  rw [T.evaluate hS z,weightedSpin_apply]
  simp only [mul_assoc, ← Finset.mul_sum]
  rw [T.pair_difference hV,mul_sub,mul_sub]

end Cover

theorem mean_bound (hν : IsFreeBoundaryState betaChi ν)
    {V : Finset Site} {w : Site → ℝ} {d : ℝ} (hd : 0 < d)
    (hw : spinForm ν V w ≤ d^2) (k : Fin (2 : ℕ+).val) :
    (∫ σ, |weightedSpin V w σ k| ∂ν.toMeasure) ≤ d := by
  have hi := Mesh.input_of_free hν
  have hmem : MemLp (fun σ : SpinConfiguration 2 => |weightedSpin V w σ k|) 2 ν.toMeasure :=
    (continuous_weightedSpin_apply 2 V w k).abs.memLp_of_hasCompactSupport (.of_compactSpace _)
  have he := StatisticalMechanics.Stiffness.Stem.sq_integral_le hmem
  simp only [sq_abs,hi.symmetric.integral_weightedSpin_sq hi.reflected.stationary] at he
  exact le_of_sq_le_sq (he.trans ((div_le_div_of_nonneg_right hw
    (by positivity)).trans (div_le_self (sq_nonneg _) (by norm_num)))) hd.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Smooth
end
