module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Contact.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Contact.Bond
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.PointSplitting.Definition
import NonzeroQFT.AngularVolume

/-!
# Strong convergence through coincident positions

A common nearest-neighbor bound and convergence at distinct positions
give local convergence in the twelve-elevenths norm, as in S21 (1).
The set of coincident positions has measure zero.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Contact

open Critical.Interaction QFTInfra.Foundation MeasureTheory Filter Metric
open PointSplitting (StrongLimit)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (ae_injective_config)
open scoped ENNReal Topology

variable {n : ℕ} {α : Fin n → ℝ} {A : Set (Config 2 n)}

theorem weight_rpow (q : ℝ) (α : Fin n → ℝ) (x : Config 2 n) :
    weight α x ^ q = weight (fun i => q * α i) x := by
  rw [weight, weight, ← Real.finsetProd_rpow _ _ fun i _ => Real.rpow_nonneg (gap_nonneg x i) _]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Real.rpow_mul (gap_nonneg x i)]
  congr 1
  ring

theorem ratio_toReal : (12 / 11 : ℝ≥0∞).toReal = 12 / 11 := by
  rw [ENNReal.toReal_div]
  norm_num

theorem ratio_ne_zero : (12 / 11 : ℝ≥0∞) ≠ 0 :=
  (ENNReal.div_pos (by norm_num) (by norm_num)).ne'

theorem ratio_ne_top : (12 / 11 : ℝ≥0∞) ≠ ⊤ :=
  ENNReal.div_ne_top (by norm_num) (by norm_num)

/-- The exponents whose twelve-elevenths power is still locally integrable. -/
def Subcritical (α : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ α i) ∧ ∀ i j, i ≠ j → 12 / 11 * (α i + α j) < 3

theorem subcritical_exponent {γ : ℝ} (h0 : 0 ≤ γ) (h : γ < 3 / 4) (n : ℕ) :
    Subcritical (exponent γ n) := by
  refine ⟨fun i => ?_, fun i j => ?_⟩
  · refine Fin.cases ?_ (fun k => ?_) i <;> simp [exponent, h0]
  · refine Fin.cases ?_ (fun k => ?_) i <;> refine Fin.cases ?_ (fun m => ?_) j <;>
      simp only [exponent, Fin.cons_zero, Fin.cons_succ, ne_eq, not_true_eq_false,
        IsEmpty.forall_iff] <;> intro _ <;> linarith

theorem Subcritical.memLp (h : Subcritical α) (hA : IsCompact A) :
    MemLp (weight α) (12 / 11) (volume.restrict A) := by
  obtain ⟨R, hR, hb⟩ := hA.isBounded.exists_pos_norm_le
  have hm := (measurable_weight α).aestronglyMeasurable (μ := volume.restrict A)
  rw [← integrable_norm_rpow_iff hm ratio_ne_zero ratio_ne_top, ratio_toReal]
  have hi := weight_integrable n (fun i => 12 / 11 * α i)
    (fun i => mul_nonneg (by norm_num) (h.1 i))
    (fun i j hij => by rw [← mul_add]; exact h.2 i j hij) R hR.le
  refine (hi.mono_set fun x hx => mem_closedBall_zero_iff.mpr (hb x hx)).congr
    (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [Real.norm_eq_abs, abs_of_nonneg (weight_nonneg α x), weight_rpow]

theorem Subcritical.integrableOn (h : Subcritical α) (hA : IsCompact A) :
    IntegrableOn (weight α) A := by
  have : IsFiniteMeasure (volume.restrict A) := ⟨by simpa using hA.measure_lt_top⟩
  refine (h.memLp hA).integrable ?_
  rw [ENNReal.le_div_iff_mul_le (by norm_num) (by norm_num)]
  norm_num

/-- A bound of the functions in a sequence at distinct positions of a ball. -/
def Dominated (α : Fin n → ℝ) (F : ℕ → Config 2 n → ℝ) : Prop :=
  ∀ R : ℝ, ∃ C : ℝ, ∀ᶠ k in atTop, ∀ x : Config 2 n, ‖x‖ ≤ R → Function.Injective x →
    |F k x| ≤ C * weight α x

variable {F H : ℕ → Config 2 n → ℝ}

theorem Dominated.sub (hF : Dominated α F) (hH : Dominated α H) :
    Dominated α (fun k => F k - H k) := by
  intro R
  obtain ⟨C, hC⟩ := hF R
  obtain ⟨D, hD⟩ := hH R
  refine ⟨C + D, ?_⟩
  filter_upwards [hC, hD] with k hk hk' x hx hi
  rw [add_mul]
  exact (norm_sub_le (F k x) (H k x)).trans (add_le_add (hk x hx hi) (hk' x hx hi))

theorem Dominated.eventually (hF : Dominated α F) (hA : IsCompact A) :
    ∃ C : ℝ, ∀ᶠ k in atTop, ∀ᵐ x ∂volume.restrict A, ‖F k x‖ ≤ C * ‖weight α x‖ := by
  obtain ⟨R, _, hb⟩ := hA.isBounded.exists_pos_norm_le
  obtain ⟨C, hC⟩ := hF R
  refine ⟨C, hC.mono fun k hk => ?_⟩
  filter_upwards [ae_restrict_mem hA.measurableSet,
    ae_restrict_of_ae (ae_injective_config n)] with x hx hi
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (weight_nonneg α x)]
  exact hk x (hb x hx) hi

theorem strongLimit_of_dominated (h : Subcritical α)
    (mF : ∀ k, AEStronglyMeasurable (F k)) (mH : ∀ k, AEStronglyMeasurable (H k))
    (hF : Dominated α F) (hH : Dominated α H)
    (hl : ∀ x, Function.Injective x → Tendsto (fun k => F k x - H k x) atTop (𝓝 0)) :
    StrongLimit F H := by
  intro A hA μ
  have hw : MemLp (weight α) (12 / 11) μ := h.memLp hA
  obtain ⟨C, hC⟩ := hF.eventually hA
  obtain ⟨D, hD⟩ := hH.eventually hA
  obtain ⟨E, hE⟩ := (hF.sub hH).eventually hA
  refine ⟨?_, ?_⟩
  · filter_upwards [hC, hD] with k hk hk'
    exact ⟨hw.of_le_mul (mF k).restrict hk, hw.of_le_mul (mH k).restrict hk'⟩
  have hm (k : ℕ) : AEStronglyMeasurable (F k - H k) μ := ((mF k).sub (mH k)).restrict
  simp only [eLpNorm_eq_lintegral_rpow_eNorm_toReal ratio_ne_zero ratio_ne_top (hm _),
    ratio_toReal]
  have hg : MemLp (fun x => E * ‖weight α x‖) (12 / 11) μ := hw.norm.const_mul E
  have ht : Tendsto (fun k => ∫⁻ x, ‖(F k - H k) x‖ₑ ^ (12 / 11 : ℝ) ∂μ) atTop
      (𝓝 (∫⁻ _, 0 ∂μ)) := by
    refine tendsto_lintegral_filter_of_dominated_convergence'
      (fun x => ‖E * ‖weight α x‖‖ₑ ^ (12 / 11 : ℝ))
      (Eventually.of_forall fun k => (hm k).eNorm.pow_const _) ?_ ?_ ?_
    · filter_upwards [hE] with k hk
      filter_upwards [hk] with x hx
      refine ENNReal.rpow_le_rpow ?_ (by norm_num)
      exact eNorm_le_iff_norm_le.mpr (hx.trans (le_abs_self _))
    · have hf := (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top ratio_ne_zero ratio_ne_top
        hg.aestronglyMeasurable).mp hg.eLpNorm_lt_top
      rw [ratio_toReal] at hf
      exact hf.ne
    · filter_upwards [ae_restrict_of_ae (ae_injective_config n)] with x hx
      have hz := (hl x hx).eNorm
      rw [eNorm_zero] at hz
      simpa only [Pi.sub_apply, ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 12 / 11)]
        using hz.ennrpow_const (12 / 11)
  rw [lintegral_zero] at ht
  simpa only [ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / (12 / 11))]
    using ht.ennrpow_const (1 / (12 / 11))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Contact
end
