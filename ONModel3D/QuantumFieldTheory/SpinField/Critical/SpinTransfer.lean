module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Mixed
public import MaximalCorrelation.Transfer

/-! Point observables in the reflected covariance form of
os/envelope.md (2). The lattice transfer estimate already handles
both bond and face-diagonal mirrors and the quotient by null vectors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory ProbabilityTheory StatisticalMechanics.PhaseDiagram
open QFTInfra.LatticeMaximalCorrelation (Normal IsLocalL2 IsReflectionPositiveState)

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}

def spinSignal (i : Fin N) (x : Site) (σ : SpinConfiguration N) : ℝ :=
  Real.sqrt (N:ℝ) * (σ x).val i

theorem continuous_spinSignal (i : Fin N) (x : Site) : Continuous (spinSignal i x) :=
  ((EuclideanSpace.proj i).continuous.comp (continuous_spin N x)).const_mul _

theorem spinSignal_local (ν : ProbabilityMeasure (SpinConfiguration N)) (i : Fin N) (x : Site) :
    IsLocalL2 ν.toMeasure {x} (spinSignal i x) := by
  have h := continuous_spinSignal i x
  exact ⟨h.measurable,h.memLp_of_hasCompactSupport (.of_compactSpace _),fun _ _ he =>
    congrArg (fun s : Spin N => Real.sqrt (N:ℝ) * s.val i) (he x rfl)⟩

theorem IsSpinSymmetric.signal_centered (hs : IsSpinSymmetric ν) (i : Fin N) (x : Site) :
    (∫ σ, spinSignal i x σ ∂ν.toMeasure) = 0 := by
  have h := hs.integral_rotate (LinearIsometryEquiv.neg ℝ) (continuous_spinSignal i x)
  have he (σ) : spinSignal i x (rotate (LinearIsometryEquiv.neg ℝ) σ) =
      -spinSignal i x σ := mul_neg _ _
  simp only [he,integral_neg] at h
  linarith

theorem IsSpinSymmetric.covariance_signal (hs : IsSpinSymmetric ν)
    (ht : IsTranslationInvariant ν) (i : Fin N) (x y : Site) :
    covariance (spinSignal i x) (spinSignal i y) ν.toMeasure = spinTwoPoint ν (x-y) := by
  rw [covariance_comm,covariance_eq_sub (spinSignal_local ν i y).memLp
    (spinSignal_local ν i x).memLp,hs.signal_centered,zero_mul,sub_zero]
  have he (σ : SpinConfiguration N) :
      (spinSignal i y * spinSignal i x) σ = (N:ℝ) * ((σ y).val i * (σ x).val i) := by
    rw [Pi.mul_apply,spinSignal,spinSignal,mul_mul_mul_comm,← sq,Real.sq_sqrt (by positivity)]
  simp only [he,integral_const_mul,hs.coordinate_pair ht]
  field_simp

theorem IsSpinSymmetric.pair_signal (hs : IsSpinSymmetric ν)
    (ht : IsTranslationInvariant ν) (n : Normal) (i : Fin N) (x y : Site) (k : ℤ) (j : ℕ) :
    n.pair ν.toMeasure k (spinSignal i x) (spinSignal i y) j =
      spinTwoPoint ν (x - n.mirror (k - j) y) :=
  hs.covariance_signal ht i x (n.mirror (k - j) y)

/-- A pointwise bound on the two reflected diagonals suffices. It need
not control arbitrary nonlinear functions of the spin at a site. -/
theorem spinTwoPoint_step (hr : IsReflectionPositiveState ν.toMeasure)
    (hs : IsSpinSymmetric ν) (hg : ∀ x, 0 ≤ spinTwoPoint ν x)
    {b : ℕ} {M : ℝ} (hm : 0 ≤ M)
    (hM : ∀ y : Site, (b:ℝ) ≤ dist y 0 → spinTwoPoint ν y ≤ M)
    (n : Normal) {x : Site} (hx : 4 * (b:ℤ) ≤ n.ht x) :
    |spinTwoPoint ν (x+n.v) - spinTwoPoint ν x| ≤ M / ((b:ℝ)+1) := by
  let i : Fin N := ⟨0,N.pos⟩
  let k : ℤ := 3 * b
  let y := (2 * (b:ℤ)) • n.v
  have hy : n.ht y = 4 * (b:ℤ) := by unfold y; rw [n.ht_zsmul_v]; ring
  have hu (w : Site) (hw : 4 * (b:ℤ) ≤ n.ht w) :
      {w} ⊆ {z | k ≤ n.ht z} := Set.singleton_subset_iff.mpr
    (show k ≤ n.ht w by unfold k; omega)
  have h := n.pair_diff_le hr (Set.finite_singleton x) (hu x hx)
    (Set.finite_singleton y) (hu y hy.ge) (spinSignal_local ν i x) (spinSignal_local ν i y) b
  have h0 : n.mirror (k - b) y = 0 := by
    rw [Normal.mirror,hy]
    unfold y k
    rw [← add_smul,show 2*(b:ℤ) + (3*b - b - 4*b) = 0 by ring,zero_smul]
  have h1 : n.mirror (k - ↑(b+1)) y = -n.v := by
    rw [Normal.mirror,hy]
    unfold y k
    rw [← add_smul,show 2*(b:ℤ) + (3*b - ↑(b+1) - 4*b) = -1 by omega,neg_one_smul]
  simp only [hs.pair_signal hr.stationary,Nat.cast_zero,sub_zero,h0,h1,sub_neg_eq_add] at h
  have hb (w : Site) (hw : 4 * (b:ℤ) ≤ n.ht w) :
      spinTwoPoint ν (w - n.mirror k w) ≤ M := by
    apply hM
    rw [dist_sub_eq_dist_add_left,zero_add,n.dist_mirror,abs_sub_comm]
    refine le_trans ?_ (le_abs_self _)
    exact_mod_cast (show (b:ℤ) ≤ n.ht w - k by unfold k; omega)
  rw [abs_sub_comm]
  refine h.trans (div_le_div_of_nonneg_right ?_ (by positivity))
  exact (Real.sqrt_le_sqrt (mul_le_mul (hb x hx) (hb y hy.ge) (hg _) hm)).trans_eq
    (Real.sqrt_mul_self hm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
