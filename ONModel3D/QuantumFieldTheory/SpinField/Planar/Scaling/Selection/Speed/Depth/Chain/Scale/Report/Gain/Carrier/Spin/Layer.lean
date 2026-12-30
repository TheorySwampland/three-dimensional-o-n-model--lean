module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Letter
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Couple.Layer
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Transport.Moment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exponentially decaying letter layers of a vector, charged with the
moments of its hidden and private inputs. The rate and the constant do
not depend on the scale of the letters. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin

open Finset MeasureTheory ProbabilityTheory Reference
open Critical Stress.Fixed
open NonGaussian (betaChi)
open Meet.Reading (Hilbert)
open Real (exp)
open scoped Classical ENNReal ProbabilityTheory

local notation "Ω" => SpinConfiguration 2

private theorem moment_scale {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Letters A} (c : ℝ) (Y : Hilbert p) (k : ℕ) :
    lpNorm (c • Y : Hilbert p) k p.toMeasure = |c| * lpNorm Y k p.toMeasure := by
  rw [← toReal_eLpNorm,eLpNorm_congr_ae (Lp.coeFn_smul c Y),eLpNorm_const_smul,ENNReal.toReal_mul,
    toReal_eLpNorm]
  rfl

theorem letter_layers {ν : ProbabilityMeasure Ω} (hν : IsFreeBoundaryState betaChi ν) :
    ∃ δ > (0:ℝ), ∀ k : ℕ, 0 < k → ∀ κ > (0:ℝ), ∃ d > (0:ℝ), ∃ C > (0:ℝ),
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
      {L : ℕ} {p : Letters A} {P : Recovery.Letter.Sensor A 0 L} {δ' a : ℝ} (h : Reported ν p P κ δ')
      {F : Hilbert p} {X : Ω → ℝ} {V : Ω → A → ℝ}, δ' ≤ δ → Reads (reader P) ν F X V →
      Bounded X V → DependsOn X (box (3*L+1) : Set Site) →
      (∀ b, DependsOn (fun σ => V σ b) (box L : Set Site)) → 0 < a →
      lpNorm X (4*k:ℕ) ν.toMeasure ≤ a → lpNorm (total V) (4*k:ℕ) ν.toMeasure ≤ a →
        Decays p (2*k) d (C*a) (canon h.entries_pos F) := by
  obtain ⟨δ,hδ,htail⟩ := vector_tail hν
  refine ⟨δ,hδ,fun k hk κ hκ => ?_⟩
  obtain ⟨C,hC,c,hc,htail⟩ := htail k hk
  let B := 1+κ⁻¹
  have hB : 0 < B := by positivity
  let D := max (C*exp c) (2*exp (35*c))
  have hD : 0 < D := lt_max_of_lt_left (by positivity)
  have hr : 0 < 1-exp (-(c/2)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith only [hc]))
  refine ⟨c/2,by positivity,D*B*(1-exp (-(c/2)))⁻¹,by positivity,?_⟩
  intro A _ _ _ _ L p P δ' a h F X V hδ' hF hb hX hV ha hXa hVa
  let T := B*a
  have hT : 0 < T := mul_pos hB ha
  have hC₀ := source_centered hκ h.floor hb hX hV
  have hvec := reads_vector h hb hX hV hF
  let R : Ω → ℝ := fun σ => |X σ|+κ⁻¹*total V σ
  have hX' := abs_bounded hb.1
  have hV' := total_bounded hb.2
  have hR : IsBoundedObservable R := hX'.add (hV'.smul _)
  have h4k : (1:ℝ≥0∞) ≤ (4*k:ℕ) := by exact_mod_cast (show 1 ≤ 4*k by omega)
  have hRsize : lpNorm R (4*k:ℕ) ν.toMeasure ≤ T := by
    have h₁ : lpNorm (fun σ => |X σ|) (4*k:ℕ) ν.toMeasure = lpNorm X (4*k:ℕ) ν.toMeasure := by
      rw [← toReal_eLpNorm,← toReal_eLpNorm]
      exact congrArg ENNReal.toReal (eLpNorm_norm (f := X) hb.1.1.aestronglyMeasurable)
    have h₂ : lpNorm (fun σ => κ⁻¹*total V σ) (4*k:ℕ) ν.toMeasure =
        κ⁻¹*lpNorm (total V) (4*k:ℕ) ν.toMeasure := by
      have := lpNorm_const_smul κ⁻¹ (total V) ν.toMeasure (p := (4*k:ℕ))
      rw [coe_nnNorm,Real.norm_of_nonneg (inv_nonneg.mpr hκ.le)] at this
      exact this
    refine (lpNorm_add_le (bounded_memLp hX' ν _) h4k).trans ?_
    rw [h₁,h₂]
    exact (add_le_add hXa (mul_le_mul_of_nonneg_left hVa (inv_nonneg.mpr hκ.le))).trans_eq
      (by unfold T B; ring)
  have hRpow : ∫ σ, R σ^(4*k) ∂ν.toMeasure ≤ T^(4*k) := by
    have hR₀ (σ : Ω) : 0 ≤ R σ := add_nonneg (abs_nonneg _)
      (mul_nonneg (inv_nonneg.mpr hκ.le) (total_nonneg _ _))
    have := (lpNorm_power hR.1.aestronglyMeasurable (show 0 < 4*k by omega) (μ := ν.toMeasure)).symm
    refine (integral_congr_ae (.of_forall fun σ => ?_)).trans_le (this.trans_le
      (pow_le_pow_left₀ lpNorm_nonneg hRsize _))
    rw [abs_of_nonneg (hR₀ σ)]
  let H : (Site → A) → Ω → ℝ := fun w σ => T⁻¹*source P X V w σ
  have hH : Centered L 1 H := ⟨hC₀.toLocal.const_mul _,fun w σ τ e => congrArg (T⁻¹*·) (hC₀.spins w e)⟩
  have hHF : h.vector H = T⁻¹ • F := by
    rw [h.vector_mul hC₀.toLocal,hvec]
  have hmoment : ∫ q, |lift H q|^(4*k) ∂joint (reader P) ν ≤ 1 := by
    have h₁ (q : Ω × (Site → A)) : |lift H q|^(4*k) ≤ (T⁻¹)^(4*k)*R q.1^(4*k) := by
      rw [← mul_pow]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ _
      change |T⁻¹*source P X V q.2 q.1| ≤ _
      rw [abs_mul,abs_of_pos (inv_pos.mpr hT)]
      exact mul_le_mul_of_nonneg_left (source_bound hκ h.floor q.2 q.1) (inv_pos.mpr hT).le
    have hRb : IsBoundedObservable fun σ => R σ^(4*k) := by
      obtain ⟨M,hM⟩ := hR.2
      exact ⟨hR.1.pow_const _,M^(4*k),fun σ => by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hM σ) _⟩
    have hhid := hidden (reader P) ν
    have h₂ : ∫ q : Ω × (Site → A), R q.1^(4*k) ∂joint (reader P) ν = ∫ σ, R σ^(4*k) ∂ν.toMeasure := by
      conv_rhs => rw [← hhid.map_eq]
      exact (integral_map hhid.measurable.aemeasurable (by
        rw [hhid.map_eq]; exact hRb.1.aestronglyMeasurable)).symm
    have hi : Integrable (fun q : Ω × (Site → A) => R q.1^(4*k)) (joint (reader P) ν) := by
      obtain ⟨M,hM⟩ := hRb.2
      exact (integrable_const M).mono' (hRb.1.comp measurable_fst).aestronglyMeasurable
        (.of_forall fun q => hM q.1)
    refine (integral_mono_of_nonneg (.of_forall fun q => by positivity) (hi.const_mul _)
      (.of_forall h₁)).trans ?_
    rw [integral_const_mul,h₂]
    refine (mul_le_mul_of_nonneg_left hRpow (by positivity)).trans_eq ?_
    rw [← mul_pow,inv_mul_cancel₀ hT.ne',one_pow]
  have hF' : MemLp F (2*k:ℕ) p.toMeasure ∧ lpNorm F (2*k:ℕ) p.toMeasure ≤ T := by
    obtain ⟨h₁,h₂⟩ := h.vector_moment hH.toLocal (show 0 < 4*k by omega)
    have h₃ : lpNorm (h.vector H) (4*k:ℕ) p.toMeasure ≤ 1 :=
      (pow_le_one_iff_of_nonneg lpNorm_nonneg (show 4*k ≠ 0 by omega)).mp (h₂.trans hmoment)
    have hle : ((2*k:ℕ):ℝ≥0∞) ≤ (4*k:ℕ) := by exact_mod_cast (show 2*k ≤ 4*k by omega)
    have h₄ : lpNorm (h.vector H) (2*k:ℕ) p.toMeasure ≤ 1 := by
      refine le_trans ?_ h₃
      rw [← toReal_eLpNorm,← toReal_eLpNorm]
      exact ENNReal.toReal_mono h₁.ne (eLpNorm_le_eLpNorm_of_exponent_le hle)
    have h₅ : F = T • h.vector H := by rw [hHF,smul_smul,mul_inv_cancel₀ hT.ne',one_smul]
    have h₆ := h₁.mono_exponent hle
    refine ⟨?_,?_⟩
    · rw [h₅]
      exact (h₆.const_smul T).ae_eq (Lp.coeFn_smul T _).symm
    · rw [h₅,moment_scale,abs_of_pos hT]
      exact mul_le_of_le_one_right hT.le h₄
  have hloc (n : ℕ) : MemLp ((Hilbert.sample p h.entries_pos).localize (box n) F) (2*k:ℕ) p.toMeasure ∧
      lpNorm ((Hilbert.sample p h.entries_pos).localize (box n) F) (2*k:ℕ) p.toMeasure ≤ T := by
    have h₁ := Transport.localize_moment h.entries_pos (box n) F (2*k) (by omega)
    refine ⟨h₁.trans_lt hF'.1,le_trans ?_ hF'.2⟩
    rw [← toReal_eLpNorm,← toReal_eLpNorm]
    exact ENNReal.toReal_mono hF'.1.ne h₁
  have hDT : T ≤ D*T := by
    refine le_mul_of_one_le_left hT.le (le_trans ?_ (le_max_right _ _))
    have : 1 ≤ exp (35*c) := Real.one_le_exp (by positivity)
    linarith only [this]
  have hfinal := canon_decays (hp := h.entries_pos) (V := F) (k := 2*k) (D := D*T) hc
    ((hloc 0).2.trans hDT) fun r => ?_
  · exact hfinal.mono le_rfl le_rfl (by unfold T; ring_nf; exact le_rfl)
  · rcases Nat.lt_or_ge r 34 with hr | hr
    · rw [← toReal_eLpNorm,eLpNorm_congr_ae (Lp.coeFn_sub _ _),toReal_eLpNorm]
      refine (lpNorm_sub_le (hloc _).1 (by exact_mod_cast (show 1 ≤ 2*k by omega))).trans ?_
      refine (add_le_add (hloc _).2 (hloc _).2).trans ?_
      have h₁ : 1 ≤ exp (35*c)*exp (-(c*(r+1:ℕ))) := by
        rw [← Real.exp_add]
        refine Real.one_le_exp ?_
        have : ((r+1:ℕ):ℝ) ≤ 35 := by exact_mod_cast (show r+1 ≤ 35 by omega)
        linarith only [mul_le_mul_of_nonneg_left this hc.le]
      calc
        _ = 2*1*T := by ring
        _ ≤ 2*(exp (35*c)*exp (-(c*(r+1:ℕ))))*T := by gcongr
        _ = 2*exp (35*c)*T*exp (-(c*(r+1:ℕ))) := by ring
        _ ≤ _ := by gcongr; exact le_max_right _ _
    · have h₁ := htail h hδ' hH le_rfl hmoment (show 2*1+32 ≤ r by omega) (Nat.le_succ r)
      rw [hHF,map_smul,map_smul,← smul_sub,moment_scale,abs_of_pos (inv_pos.mpr hT),
        inv_mul_le_iff₀ hT,mul_one] at h₁
      refine h₁.trans ?_
      have h₂ : exp (-(c*r)) = exp c*exp (-(c*(r+1:ℕ))) := by
        rw [← Real.exp_add]
        congr 1
        push_cast
        ring
      rw [h₂]
      calc
        _ = C*exp c*T*exp (-(c*(r+1:ℕ))) := by ring
        _ ≤ _ := by gcongr; exact le_max_left _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin
