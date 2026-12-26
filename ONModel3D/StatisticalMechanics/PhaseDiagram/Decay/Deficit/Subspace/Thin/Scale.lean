module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace.Thin.Frame
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Count.Schatten

/-! Scaling a zero-field cumulant while translating every slot to the doubled slab. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace

open Finset MeasureTheory Terminal Table.Partition

variable {N : ℕ+} {β : ℝ} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
    {R n : ℕ} {S V : Finset Site} {t : ℤ}

def ratio (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (R : ℕ) : ℝ :=
  Real.sqrt (unit i j ν (2*R)) / Real.sqrt (unit i j ν R)

theorem ratio_nonneg : 0 ≤ ratio i j ν R := div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

theorem unit_pos (h : Setting β ν i j) (hR : 1 ≤ R) : 0 < unit i j ν R := by
  have hd := (Growth.profile h.state h.ne).double_pos R
  unfold unit
  positivity

theorem ratio_le (h : Setting β ν i j) (hR : 1 ≤ R) : ratio i j ν R ≤ 3 := by
  have hp := Growth.profile h.state h.ne
  have hu := unit_pos h hR
  have ha : unit i j ν (2*R) ≤ 8*unit i j ν R := by
    simp only [unit, Nat.cast_mul, Nat.cast_ofNat, mul_pow, ← mul_assoc, show (2:ℝ)^3 = 8 by norm_num]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact pow_le_pow_left₀ (hp.double_pos _).le (hp.double_anti (by omega)) 2
  rw [ratio, div_le_iff₀ (by positivity), Real.sqrt_le_iff]
  rw [mul_pow, Real.sq_sqrt hu.le]
  exact ⟨by positivity, ha.trans (by linarith)⟩

theorem zero_scale (h : Setting β ν i j) (hR : 1 ≤ R) (x : Fin n → ↥S) :
    zero i j ν R S x = ratio i j ν R ^ n * zero i j ν (2*R) S x := by
  have hu := unit_pos h hR
  have hv := unit_pos h (show 1 ≤ 2*R by omega)
  rw [Cumulant.Count.zero_eq, Cumulant.Count.zero_eq, ratio, div_pow]
  field_simp

/-- Moving the same sites in every slot and changing the normalization. -/
theorem zero_move (h : Setting β ν i j) (hR : 1 ≤ R)
    (e : ↥S → ↥V) (he : ∀ x, (e x).val = slide t x.val) (x : Fin n → ↥S) :
    zero i j ν R S x = ratio i j ν R ^ n * zero i j ν (2*R) V (e ∘ x) := by
  rw [zero_scale h hR x]
  refine congrArg (_ * ·) ?_
  have hh := joint_shift (i := i) (j := j) (R := 2*R) (Growth.reflected h.state).1 t
    (fun a => (x a).val) univ
  unfold zero Tensor.joint scaled
  simp only [Function.comp_apply, he]
  exact hh.symm

theorem injective_move (e : ↥S → ↥V) (he : ∀ x, (e x).val = slide t x.val) :
    Function.Injective e := by
  intro x y h
  exact Subtype.ext (slide_inj t ((he x).symm.trans ((congrArg Subtype.val h).trans (he y))))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Subspace
end
