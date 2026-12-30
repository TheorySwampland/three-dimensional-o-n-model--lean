module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Posterior
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Near
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Truncate
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Terminal.Evaluation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The vector of a central function depends on far letters only by an
exponentially small amount. One bounded moment of the function gives
the bound for half of that moment, uniformly in the block width. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open MeasureTheory ProbabilityTheory StatisticalMechanics NonGaussian Reference
open Meet.Reading (Hilbert)
open Stress.Fixed.Gap.Report (Test)
open Recovery.Layer.Band (domain)
open Recovery.Letter (Sensor Word)
open Spin (joint)
open Real (exp)
open scoped Classical ENNReal ProbabilityTheory
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω}

/-- Posterior means of a central function over two boxes of letters. -/
theorem vector_tail (hν : IsFreeBoundaryState betaChi ν) :
    ∃ δ > (0:ℝ), ∀ k : ℕ, 0 < k → ∃ C > (0:ℝ), ∃ c > (0:ℝ),
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
      {L m n N : ℕ} {p : Letters A} {P : Sensor A 0 L} {κ δ' M : ℝ} {H : (Site → A) → Ω → ℝ}
      (h : Reported ν p P κ δ'), δ' ≤ δ → Centered L m H → 1 ≤ M →
      (∫ q, |lift H q|^(4*k) ∂joint (reader P) ν) ≤ M → 2*m+32 ≤ n → n ≤ N →
      lpNorm ((Hilbert.sample p h.entries_pos).localize (box N) (h.vector H) -
        (Hilbert.sample p h.entries_pos).localize (box n) (h.vector H) : Hilbert p)
          (2*k : ℕ) p.toMeasure ≤ C * M * exp (-(c*n)) := by
  obtain ⟨δ,C₁,c₁,hδ,hC₁,hc₁,hnear⟩ := near hν
  refine ⟨δ,hδ,fun k hk => ?_⟩
  obtain ⟨B₁,hB₁,hdec⟩ := power_decay 2 (show 0 < c₁/2 by positivity)
  let C₃ := max 1 (C₁*B₁)
  let c₃ := c₁/(32*k)
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  refine ⟨5*9^k*C₃,by positivity,c₃,by positivity,?_⟩
  intro A _ _ _ _ L m n N p P κ δ' M H h hδ' hH hM hHM hn hN
  let s := C₃ * exp (-(c₃*n))
  have hs : 0 < s := by positivity
  let U := domain n
  have hUn : U ⊆ box n := Critical.Cut.box_subset (Nat.sub_le n 4)
  have hmn : m ≤ n := by omega
  have hsmall : P.Small n (domain n) δ := fun v hv => (h.small n (by omega) v hv).trans hδ'
  obtain ⟨Z,⟨BZ,hBZ⟩,hZ,hZm,hcmp⟩ := hnear (h.records n) (show m+16 ≤ n by omega) hsmall
  have hε : (∫ q, Z ((box n).restrict q.2,q.1) ∂joint (reader P) ν) ≤ s^(8*k) := by
    rw [h.integral hBZ]
    refine hZm.trans ?_
    have h₁ : exp (-(c₁*((n:ℝ)-m))) ≤ exp (-(c₁/2*n)) := by
      refine Real.exp_le_exp.mpr ?_
      have : 2*(m:ℝ) ≤ n := by exact_mod_cast (show 2*m ≤ n by omega)
      nlinarith only [this,hc₁]
    have h₂ := hdec n (Nat.cast_nonneg n)
    calc
      _ ≤ C₁ * ((1+(n:ℝ))^2 * exp (-(c₁/2*n))) := by
        rw [mul_assoc]
        gcongr
      _ ≤ C₁ * (B₁ * exp (-(c₁/2/2*n))) := mul_le_mul_of_nonneg_left h₂ hC₁.le
      _ = C₁*B₁ * exp (-(c₃*n))^(8*k) := by
        rw [← Real.exp_natCast_mul,mul_assoc]
        congr 3
        unfold c₃
        push_cast
        field_simp
        ring
      _ ≤ C₃^(8*k) * exp (-(c₃*n))^(8*k) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact (le_max_right _ _).trans (le_self_pow₀ (le_max_left _ _) (by omega))
      _ = _ := (mul_pow ..).symm
  let r (n : ℕ) := (box n).restrict (π := fun _ => A)
  have hrm (n : ℕ) : Measurable (r n) := Finset.measurable_restrict _
  let X (w : Site → A) := mean P ν N H (r N w) - mean P ν n H (r n w)
  have hmm (j : ℕ) : Measurable fun w => mean P ν j H (r j w) :=
    (measurable_of_finite (mean P ν j H)).comp (hrm j)
  have hXm : Measurable X := (hmm N).sub (hmm n)
  have hHN : Local N H := hH.toLocal.mono (hmn.trans hN)
  have hHn : Local n H := hH.toLocal.mono hmn
  have he : ((Hilbert.sample p h.entries_pos).localize (box N) (h.vector H) -
      (Hilbert.sample p h.entries_pos).localize (box n) (h.vector H) : Hilbert p)
        =ᵐ[p.toMeasure] X := by
    rw [h.localize_vector hHN,h.localize_vector hHn]
    filter_upwards [Lp.coeFn_sub ((Hilbert.tests p).expand (box N) (mean P ν N H))
      ((Hilbert.tests p).expand (box n) (mean P ν n H)),Meet.Terminal.evaluate_word p (box N)
        (mean P ν N H),Meet.Terminal.evaluate_word p (box n) (mean P ν n H)] with w h₁ h₂ h₃
    rw [h₁,Pi.sub_apply,h₂,h₃]
    rfl
  have hfin {j : ℕ} (f : Word A j → ℝ) : Integrable (fun w => f (r j w)) p.toMeasure :=
    (Integrable.of_finite (f := f) (μ := p.toMeasure.map (r j))).comp_measurable (hrm j)
  obtain ⟨BH,hBH⟩ := hH.toLocal.bounded
  let z (j : ℕ) (w : Site → A) := ∫ σ, Z (r n w,σ) ∂P.posterior ν j (r j w)
  let q₂ (j : ℕ) (w : Site → A) := ∫ σ, H w σ^2 ∂P.posterior ν j (r j w)
  have hre {j : ℕ} (hj : n ≤ j) (w : Site → A) : r n (extend (r j w)) = r n w :=
    funext fun i => dite_eq_left (Critical.Cut.box_subset hj i.property)
  have hle {j : ℕ} (hj : n ≤ j) (w : Site → A) : H (extend (r j w)) = H w :=
    hH.letters fun i hi => dite_eq_left (Critical.Cut.box_subset (hmn.trans hj) hi)
  have hzt {j : ℕ} (hj : n ≤ j) : Test (fun q : Word A j × Ω => Z (r n (extend q.1),q.2)) BZ :=
    ⟨measurable_from_prod_countable_right fun y => hBZ.1.comp (measurable_prodMk_left (x := r n (extend y))),
      fun q => hBZ.2 _⟩
  have hqt (j : ℕ) : Test (fun q : Word A j × Ω => H (extend q.1) q.2^2) (BH^2) :=
    ⟨measurable_from_prod_countable_right fun y => (hH.measurable (extend y)).pow_const 2,
      fun q => by
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hBH _ _) 2⟩
  have hzi {j : ℕ} (hj : n ≤ j) : Integrable (z j) p.toMeasure ∧
      (∫ w, z j w ∂p.toMeasure) ≤ s^(8*k) := by
    refine ⟨(hfin fun y => ∫ σ, Z (r n (extend y),σ) ∂P.posterior ν j y).congr
      (.of_forall fun w => ?_),le_trans (le_of_eq ?_) hε⟩
    · simp only [hre hj,z]
    · have h₁ := h.expect (hzt hj)
      simpa only [show ∀ w, r n (extend ((box j).restrict w)) = r n w from hre hj] using h₁
  have hqi {j : ℕ} (hj : n ≤ j) : Integrable (q₂ j) p.toMeasure ∧
      (∫ w, q₂ j w ∂p.toMeasure) ≤ 2*M := by
    refine ⟨(hfin fun y => ∫ σ, H (extend y) σ^2 ∂P.posterior ν j y).congr
      (.of_forall fun w => ?_),?_⟩
    · simp only [hle hj,q₂]
    · have h₁ := h.expect (hqt j)
      simp only [show ∀ w, H (extend ((box j).restrict w)) = H w from hle hj] at h₁
      obtain ⟨B,hB⟩ := hH.toLocal.test
      have hi (a : ℕ) : Integrable (fun q => |lift H q|^a) (joint (reader P) ν) :=
        Integrable.of_bound (hB.1.abs.pow_const a).aestronglyMeasurable (B^a) (.of_forall fun q => by
          rw [Real.norm_eq_abs,abs_pow,abs_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hB.2 q) a)
      have h₂ : (∫ q, H q.2 q.1^2 ∂joint (reader P) ν) ≤
          ∫ q, (1+|lift H q|^(4*k)) ∂joint (reader P) ν := by
        refine integral_mono ((hi 2).congr (.of_forall fun q => sq_abs _))
          ((integrable_const 1).add (hi _)) fun q => ?_
        change H q.2 q.1^2 ≤ 1+|H q.2 q.1|^(4*k)
        rw [← sq_abs]
        rcases le_total |H q.2 q.1| 1 with hx | hx
        · exact (pow_le_one₀ (abs_nonneg _) hx).trans (le_add_of_nonneg_right (by positivity))
        · exact (pow_le_pow_right₀ hx (by omega)).trans (le_add_of_nonneg_left zero_le_one)
      rw [integral_add (integrable_const 1) (hi _),integral_const,probReal_univ,one_smul] at h₂
      exact h₁.trans_le (h₂.trans (by linarith only [hHM,hM]))
  have hpoint {T : ℝ} (hT : 0 < T) (w : Site → A) :
      |X w| ≤ T*(z N w + z n w) + (q₂ N w + q₂ n w)/T := by
    have hu {j : ℕ} (hj : n ≤ j) : mean P ν j H (r j w) = ∫ σ, H w σ ∂P.posterior ν j (r j w) := by
      rw [mean,hle hj]
    change |mean P ν N H (r N w) - mean P ν n H (r n w)| ≤ _
    rw [hu hN,hu le_rfl]
    refine truncate (B := BH) ⟨hH.measurable w,hBH w⟩ (hH.spins w) hT fun f hf hl => ?_
    have hg {j : ℕ} (hj : n ≤ j) : (∫ σ, ∫ ξ, f ξ ∂(resample P (r n w) U σ).toMeasure
        ∂P.posterior ν j (r j w)) = ∫ σ, f σ ∂P.posterior ν j (r j w) := by
      have h₁ (σ : Ω) : resample P (r n w) U σ = resample P (r j w) U σ :=
        resample_same P hUn (hUn.trans (Critical.Cut.box_subset hj)) (fun _ _ => rfl) σ
      simp only [h₁]
      exact Stress.Fixed.Construction.Posterior.conditioned.gibbs _ (P.measurable_code _) 0
        (free_isGibbs hν) _ hf
    rw [← hg hN,← hg le_rfl]
    exact mean_distance (resample_test hf) (hBZ.comp measurable_prodMk_left)
      fun σ τ => hcmp (r n w) σ τ f hf hl
  have h₁ : (∫ w, |X w| ∂p.toMeasure) ≤ 6*M*s^(4*k) := by
    have hT : 0 < (s^(4*k))⁻¹ := by positivity
    obtain ⟨a₁,b₁⟩ := hzi hN
    obtain ⟨a₂,b₂⟩ := hzi le_rfl
    obtain ⟨a₃,b₃⟩ := hqi hN
    obtain ⟨a₄,b₄⟩ := hqi le_rfl
    refine (integral_mono_of_nonneg (.of_forall fun w => abs_nonneg _)
      (((a₁.add a₂).const_mul _).add ((a₃.add a₄).div_const _)) (.of_forall (hpoint hT))).trans ?_
    have he : (∫ w, ((s^(4*k))⁻¹*(z N w + z n w) + (q₂ N w + q₂ n w)/(s^(4*k))⁻¹) ∂p.toMeasure) =
        (s^(4*k))⁻¹*((∫ w, z N w ∂p.toMeasure) + ∫ w, z n w ∂p.toMeasure) +
          ((∫ w, q₂ N w ∂p.toMeasure) + ∫ w, q₂ n w ∂p.toMeasure)/(s^(4*k))⁻¹ := by
      rw [← integral_add a₁ a₂,← integral_add a₃ a₄,← integral_const_mul,← integral_div]
      exact integral_add ((a₁.add a₂).const_mul _) ((a₃.add a₄).div_const _)
    refine he.trans_le ?_
    have hs₈ : s^(8*k) = s^(4*k)*s^(4*k) := by rw [← pow_add]; congr 1; ring
    rw [div_inv_eq_mul]
    calc
      _ ≤ (s^(4*k))⁻¹*(s^(8*k)+s^(8*k)) + (2*M+2*M)*s^(4*k) := by gcongr
      _ = (2+4*M)*s^(4*k) := by
        rw [hs₈]
        field_simp
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hM]) (by positivity)
  have hi (j a : ℕ) : Integrable (fun w => |mean P ν j H (r j w)|^a) p.toMeasure :=
    hfin fun y => |mean P ν j H y|^a
  have hpow (w : Site → A) : (1+|X w|)^(4*k) ≤ 3^(4*k)*(1+(|mean P ν N H (r N w)|^(4*k) +
      |mean P ν n H (r n w)|^(4*k))) := by
    refine (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl (abs_sub _ _)) _).trans ?_
    exact triple_power (abs_nonneg _) (abs_nonneg _) _
  have hI := ((integrable_const (μ := p.toMeasure) (1:ℝ)).add
    ((hi N (4*k)).add (hi n (4*k)))).const_mul (3^(4*k))
  have hj : Integrable (fun w => (1+|X w|)^(4*k)) p.toMeasure :=
    hI.mono' ((hXm.abs.const_add 1).pow_const _).aestronglyMeasurable (.of_forall fun w => by
      rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      exact hpow w)
  have h₂ : (∫ w, (1+|X w|)^(4*k) ∂p.toMeasure) ≤ 3^(4*k)*(3*M) := by
    refine (integral_mono hj hI hpow).trans ?_
    have he' : (∫ w, 3^(4*k)*(1+(|mean P ν N H (r N w)|^(4*k) + |mean P ν n H (r n w)|^(4*k)))
        ∂p.toMeasure) = 3^(4*k)*(1+((∫ w, |mean P ν N H (r N w)|^(4*k) ∂p.toMeasure) +
          ∫ w, |mean P ν n H (r n w)|^(4*k) ∂p.toMeasure)) := by
      have h₀ : (∫ _, (1:ℝ) ∂p.toMeasure) = 1 := by rw [integral_const,probReal_univ,one_smul]
      rw [integral_const_mul,← integral_add (hi N _) (hi n _)]
      refine congrArg (3^(4*k)*·) ?_
      refine Eq.trans ?_ (congrArg (· + _) h₀)
      exact integral_add (integrable_const 1) ((hi N _).add (hi n _))
    refine he'.trans_le (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have a₁ := (h.mean_moment hHN (show 0 < 4*k by omega)).trans hHM
    have a₂ := (h.mean_moment hHn (show 0 < 4*k by omega)).trans hHM
    linarith only [a₁,a₂,hM]
  have h₃ := interpolate hXm hk hM hs.le ((hfin _).sub (hfin _)) h₁ hj h₂
  rw [← toReal_eLpNorm,eLpNorm_congr_ae he,toReal_eLpNorm]
  have h₄ := (lpNorm_power hXm.aestronglyMeasurable (show 0 < 2*k by omega)).trans_le h₃
  refine ((pow_le_pow_iff_left₀ lpNorm_nonneg (by positivity) (by omega)).mp h₄).trans_eq ?_
  unfold s
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
