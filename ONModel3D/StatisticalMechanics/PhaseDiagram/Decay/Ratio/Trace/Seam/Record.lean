module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Seam.Kernel

/-! The table of a record of a seam and its complex integral over one side,
plateau/seamfield.md. The integral is real, because the reflection of one coordinate of
the plane conjugates all labels, and it is square integrable over the records. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Seam

open MeasureTheory ProbabilityTheory Product
open StatisticalMechanics.LeeYang (mean prior partition)
open LayerBridge.Capacity (exchange continuous_exchange)
open QuantumFieldTheory.SpinField.Critical.Charge (coord continuous_coord)
open FixedCenter.Large.Charge (Pairing.flip Pairing.flip_apply)
open scoped ComplexConjugate InnerProductSpace NNReal

variable {I E : Type*} [Fintype I] [Fintype E] {N : ℕ+} {i j : Fin N}
  {u v : E → I} {J : E → ℝ} {b : I → ℝ≥0} {ρ : Site → I} {κ : ℝ}

/-- The integral of a word over one side of a seam at a record. -/
def half (i j : Fin N) (u v : E → I) (J : E → ℝ) (b : I → ℝ≥0) (ρ : Site → I) (W : Word)
    (q : Record I N) : ℂ :=
  ∫ σ, observe i j (σ ∘ ρ) W * factor i j b q σ * (Real.exp (exchange u v J σ) : ℂ) ∂prior I N

/-- The table of a record. -/
def record [DecidableEq I] (i j : Fin N) (u v : E → I) (J : E → ℝ) (b : I → ℝ≥0) (ρ : Site → I)
    (κ : ℝ) (q : Record I N) : Table :=
  sided i j (energy i j u v J (fun x => b x) q.1) ρ
    (κ * partition (energy i j u v J (fun x => b x) q.1)) (points (load q.2 false))
    (points (load q.2 true))

omit [Fintype I] in
theorem continuous_tone (i j : Fin N) (p : I × Bool) :
    Continuous fun σ : I → Spin N => tone i j σ p := by
  have h : Continuous fun σ : I → Spin N => coord i j (σ p.1) :=
    (continuous_coord i j).comp (continuous_apply p.1)
  unfold tone
  split_ifs
  exacts [Complex.continuous_conj.comp h, h]

theorem continuous_factor (i j : Fin N) (b : I → ℝ≥0) (q : Record I N) :
    Continuous (factor i j b q) :=
  (continuous_finsetProd _ fun p _ => (continuous_tone i j p).pow _).mul
    (Complex.continuous_ofReal.comp (continuous_tail i j _ q.1).rexp)

theorem continuous_half (i j : Fin N) (u v : E → I) (J : E → ℝ) (b : I → ℝ≥0) (ρ : Site → I)
    (W : Word) (q : Record I N) : Continuous fun σ : I → Spin N =>
      observe i j (σ ∘ ρ) W * factor i j b q σ * (Real.exp (exchange u v J σ) : ℂ) :=
  ((continuous_side i j ρ W).mul (continuous_factor i j b q)).mul
    (Complex.continuous_ofReal.comp (continuous_exchange (u := u) (v := v) (J := J) N).rexp)

/-- The reflection of the second coordinate of the plane at every site. -/
def turnover (j : Fin N) (σ : I → Spin N) : I → Spin N := rotateAll (Pairing.flip j) σ

omit [Fintype I] in
theorem turnover_apply (σ : I → Spin N) (x : I) (l : Fin N) :
    (turnover j σ x).val l = if l = j then -(σ x).val l else (σ x).val l :=
  Pairing.flip_apply j l (σ x).val

omit [Fintype I] in
theorem coord_turnover (hij : i ≠ j) (σ : I → Spin N) (x : I) :
    coord i j (turnover j σ x) = conj (coord i j (σ x)) := by
  simp only [coord, turnover_apply, ite_eq_right hij, ite_true, map_add, map_mul,
    Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

omit [Fintype I] in
theorem tone_turnover (hij : i ≠ j) (σ : I → Spin N) (p : I × Bool) :
    tone i j (turnover j σ) p = conj (tone i j σ p) := by
  unfold tone
  split_ifs <;> rw [coord_turnover hij]

omit [Fintype I] in
theorem observe_turnover (hij : i ≠ j) (ρ : Site → I) (σ : I → Spin N) (W : Word) :
    observe i j (turnover j σ ∘ ρ) W = conj (observe i j (σ ∘ ρ) W) := by
  have h : observe i j (turnover j σ ∘ ρ) =
      (Complex.conjAe : ℂ →ₐ[ℝ] ℂ).comp (observe i j (σ ∘ ρ)) := by
    refine MvPolynomial.algHom_ext fun l => ?_
    have hc (z : ℂ) : (Complex.conjAe : ℂ →ₐ[ℝ] ℂ) z = conj z := rfl
    rw [AlgHom.comp_apply, observe, observe, MvPolynomial.aeval_X, MvPolynomial.aeval_X, hc]
    unfold letter
    split_ifs <;> rw [Function.comp_apply, Function.comp_apply, coord_turnover hij]
  exact AlgHom.congr_fun h W

theorem factor_turnover (hij : i ≠ j) (b : I → ℝ≥0) (q : Record I N) (σ : I → Spin N) :
    factor i j b q (turnover j σ) = conj (factor i j b q σ) := by
  have h : tail i j (fun x => b x) q.1 (turnover j σ) = tail i j (fun x => b x) q.1 σ := by
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun l _ => ?_
    by_cases hl : Outer i j l
    · rw [turnover_apply, ite_eq_right hl.2]
    · simp only [field, penalty, ite_eq_right hl, zero_mul]
  simp only [factor, h, tone_turnover hij, map_mul, map_prod, map_pow, Complex.conj_ofReal]

/-- The integral of a record is real. -/
theorem half_real (hij : i ≠ j) (u v : E → I) (J : E → ℝ) (b : I → ℝ≥0) (ρ : Site → I) (W : Word)
    (q : Record I N) : conj (half i j u v J b ρ W q) = half i j u v J b ρ W q := by
  have hp : MeasurePreserving (turnover (I := I) j) (prior I N) (prior I N) :=
    measurePreserving_pi _ _ (f := fun _ => rotateSpin (Pairing.flip j))
      fun _ => rotateSpin_measurePreserving _
  have h := integral_map (μ := prior I N) hp.measurable.aemeasurable
    (continuous_half i j u v J b ρ W q).aestronglyMeasurable
  rw [hp.map_eq] at h
  have he (σ : I → Spin N) : exchange u v J (turnover j σ) = exchange u v J σ :=
    Finset.sum_congr rfl fun e _ => congrArg (J e * ·) (LinearIsometryEquiv.inner_map_map _ _ _)
  refine Eq.trans ?_ h.symm
  rw [half, ← integral_conj]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  simp only [observe_turnover hij, factor_turnover hij, he, map_mul, Complex.conj_ofReal]

/-- The reading of the table of a record. -/
theorem read_record [DecidableEq I] (hij : i ≠ j) (W : Word) (q : Record I N) :
    (read (record i j u v J b ρ κ q) W : ℂ) = κ * half i j u v J b ρ W q := by
  have hH := continuous_energy i j u v J (fun x => b x) q.1
  have h1 : read (record i j u v J b ρ κ q) W = κ * (half i j u v J b ρ W q).re := by
    have hi := integral_re ((continuous_half i j u v J b ρ W q).integrable_of_hasCompactSupport
      (μ := prior I N) (.of_compactSpace _))
    simp only [RCLike.re_to_complex] at hi
    rw [record, read_sided hH, mean, mul_assoc, mul_div_cancel₀ _ (LeeYang.partition_pos hH).ne',
      half, ← hi]
    refine congrArg _ (integral_congr_ae (.of_forall fun σ => ?_))
    dsimp only
    rw [labels_load, energy, Real.exp_add, factor, ← Complex.re_mul_ofReal]
    refine congrArg _ ?_
    push_cast
    ring
  rw [h1, Complex.ofReal_mul, Complex.conj_eq_iff_re.mp (half_real hij u v J b ρ W q)]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Seam
end
