module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact.Distant
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact.Limit.Canon
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Law
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Near
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Project
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The covariance of a local function of the spins and of any function
of the spins outside a large box of cells. Given all letters it is
small, with one factor for the fourth moment of the outer function. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact

open MeasureTheory ProbabilityTheory StatisticalMechanics NonGaussian Reference
open Meet.Reading (Hilbert)
open Stress.Fixed.Gap.Report (Test)
open Recovery.Layer.Band (domain)
open Recovery.Letter (Sensor Word)
open Spin (joint)
open Real (exp)
open scoped Classical ENNReal ProbabilityTheory RealInnerProductSpace
local notation "Ω" => SpinConfiguration 2
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Block (region)

variable {ν : ProbabilityMeasure Ω}

/-- One word of letters, with any bounded function of the spins outside. -/
private theorem outside_word (hν : IsFreeBoundaryState betaChi ν) {A : Type} [Fintype A]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] {L K n : ℕ} {p : Letters A}
    {P : Sensor A 0 L} {κ δ M M' s BG : ℝ} (h : Reported ν p P κ δ) {F G' : Ω → ℝ} (hM : 1 ≤ M) (hM' : 1 ≤ M') (hs : 0 < s)
    (hF : Supported (K*(2*L+1)) F) (hG : Test G' BG)
    (hG' : ∀ σ τ : Ω, (∀ x ∉ region 0 L (domain n), σ x = τ x) → G' σ = G' τ)
    (hF₄ : (∫ σ, |F σ|^4 ∂ν.toMeasure) ≤ M) (hG₄ : (∫ σ, |G' σ|^4 ∂ν.toMeasure) ≤ M') (hn : K ≤ n)
    {Z : Word A n × Ω → ℝ} {BZ : ℝ} (hZ : Test Z BZ)
    (hZ₀ : ∀ q, 0 ≤ Z q) (hZm : (∫ q, Z q ∂words p n ⊗ₘ P.posterior ν n) ≤ s^4)
    (hc : ∀ (y : Word A n) (σ τ : Ω) (f : Ω → ℝ), Test f 1 → DependsOn f (region 0 L (box K) : Set Site) →
      |(∫ ξ, f ξ ∂(resample P y (domain n) σ).toMeasure) -
        ∫ ξ, f ξ ∂(resample P y (domain n) τ).toMeasure| ≤ Z (y,σ) + Z (y,τ)) :
    |(∫ σ, F σ * G' σ ∂ν.toMeasure) -
      ⟪(Hilbert.sample p h.entries_pos).localize (box n) (h.vector fun _ => F),
        h.vector (fun _ => G')⟫| ≤ 14*(M*M')*s := by
  let J := joint (reader P) ν
  let r := (box n).restrict (π := fun _ => A)
  have hr : Measurable r := Finset.measurable_restrict _
  obtain ⟨BF,hBF⟩ := hF.bounded
  let B := max (max BF BG) BZ
  have hFt : Test F B := ⟨hF.measurable,fun σ => (hBF σ).trans ((le_max_left _ _).trans (le_max_left _ _))⟩
  have hGt : Test G' B := ⟨hG.1,fun σ =>
    (hG.2 _).trans ((le_max_right _ _).trans (le_max_left _ _))⟩
  have hZt : Test Z B := ⟨hZ.1,fun q => (hZ.2 q).trans (le_max_right _ _)⟩
  have hB : 0 ≤ B := (abs_nonneg _).trans (hFt.2 (Stress.Fixed.exterior 0))
  let H : (Site → A) → Ω → ℝ := fun _ => F
  let a := mean P ν n H
  have hHc : Centered L K H := supported_centered hF
  have hHl : Local n H := hHc.toLocal.mono hn
  have hGl : Local 0 (fun _ : Site → A => G') := local_spins (A := A) hGt.1 hGt.2
  have ha (y : Word A n) : |a y| ≤ B := by
    have h₁ := norm_integral_le_of_norm_le_const (μ := P.posterior ν n y) (f := F) (C := B)
      (.of_forall fun σ => hFt.2 σ)
    rwa [probReal_univ,mul_one] at h₁
  let Ψ (q : Word A n × Ω) := (F q.2 - a q.1)*G' q.2
  have hΨ : Test Ψ (2*B*B) := ⟨((hFt.1.comp measurable_snd).sub ((measurable_of_finite a).comp
      measurable_fst)).mul (hGt.1.comp measurable_snd),fun q => by
    rw [abs_mul]
    refine mul_le_mul ((abs_sub _ _).trans ((add_le_add (hFt.2 _) (ha _)).trans_eq (two_mul B).symm))
      (hGt.2 _) (abs_nonneg _) (by positivity)⟩
  have hbd {f : Ω × (Site → A) → ℝ} {C : ℝ} (hf : Measurable f) (hC : ∀ q, |f q| ≤ C) : Integrable f J :=
    Integrable.of_bound hf.aestronglyMeasurable C (.of_forall hC)
  have hsp {f : Ω → ℝ} (hf : Measurable f) : (∫ q, f q.1 ∂J) = ∫ σ, f σ ∂ν.toMeasure :=
    moment_joint P hf (fun x => x) measurable_id
  have e₁ : (∫ σ, F σ * G' σ ∂ν.toMeasure) -
      ⟪(Hilbert.sample p h.entries_pos).localize (box n) (h.vector H),h.vector (fun _ => G')⟫ =
        ∫ w, ∫ σ, Ψ (r w,σ) ∂P.posterior ν n (r w) ∂p.toMeasure := by
    rw [h.expect hΨ,h.localize_vector hHl,pair_expand h hGl,
      ← hsp (f := fun σ => F σ * G' σ) (hFt.1.mul hGt.1)]
    have i₁ : Integrable (fun q : Ω × (Site → A) => F q.1 * G' q.1) J :=
      hbd ((hFt.1.mul hGt.1).comp measurable_fst) (C := B*B) fun q => by
        rw [abs_mul]
        exact mul_le_mul (hFt.2 _) (hGt.2 _) (abs_nonneg _) hB
    have i₂ : Integrable (fun q : Ω × (Site → A) => a (r q.2) * G' q.1) J :=
      hbd (((measurable_of_finite a).comp (hr.comp measurable_snd)).mul (hGt.1.comp measurable_fst))
        (C := B*B) fun q => by
          rw [abs_mul]
          exact mul_le_mul (ha _) (hGt.2 _) (abs_nonneg _) hB
    refine (integral_sub i₁ i₂).symm.trans (integral_congr_ae (.of_forall fun q => ?_))
    change F q.1*G' q.1 - a (r q.2)*G' q.1 = (F q.1 - a (r q.2))*G' q.1
    ring
  have hfin (f : Word A n → ℝ) : Integrable (fun w => f (r w)) p.toMeasure :=
    (Integrable.of_finite (f := f) (μ := p.toMeasure.map r)).comp_measurable hr
  have hG₂ : Test (fun q : Word A n × Ω => G' q.2^2) (B^2) := ⟨(hGt.1.comp measurable_snd).pow_const 2,
    fun q => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hGt.2 _) 2⟩
  have hF₂ : Test (fun q : Word A n × Ω => F q.2^4) (B^4) := ⟨(hFt.1.comp measurable_snd).pow_const 4,
    fun q => by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hFt.2 _) 4⟩
  let T := s⁻¹
  let μ := (s^2)⁻¹
  have hT : 0 < T := inv_pos.mpr hs
  have hμ : 0 < μ := by positivity
  have hI (w : Site → A) : |∫ σ, Ψ (r w,σ) ∂P.posterior ν n (r w)| ≤
      4*T*μ*(∫ σ, Z (r w,σ) ∂P.posterior ν n (r w)) +
        (2*T/μ+2/T)*(∫ σ, G' σ^2 ∂P.posterior ν n (r w)) +
          2/T*(∫ σ, F σ^4 ∂P.posterior ν n (r w)) + 0 := by
    rw [add_zero]
    exact word_split (m := K) hν (r w) hFt (hHc.spins fun _ => Classical.arbitrary A) hGt
      hG' (hZt.comp measurable_prodMk_left) (fun σ => hZ₀ _) hT hμ
        (hc (r w))
  have hZi := hfin fun y => ∫ σ, Z (y,σ) ∂P.posterior ν n y
  have hGi := hfin fun y => ∫ σ, G' σ^2 ∂P.posterior ν n y
  have hFi := hfin fun y => ∫ σ, F σ^4 ∂P.posterior ν n y
  have k₁ : (∫ w, ∫ σ, Z (r w,σ) ∂P.posterior ν n (r w) ∂p.toMeasure) ≤ s^4 := by
    rw [h.expect hZt,h.integral hZt]
    exact hZm
  have k₂ : (∫ w, ∫ σ, G' σ^2 ∂P.posterior ν n (r w) ∂p.toMeasure) ≤ 2*M' := by
    rw [h.expect hG₂,hsp (hGt.1.pow_const 2)]
    refine (second_fourth hGt).trans ?_
    linarith only [hG₄,hM']
  have k₃ : (∫ w, ∫ σ, F σ^4 ∂P.posterior ν n (r w) ∂p.toMeasure) ≤ M := by
    rw [h.expect hF₂,hsp (hFt.1.pow_const 4)]
    refine (integral_congr_ae (.of_forall fun σ => ?_)).trans_le hF₄
    exact (Even.pow_abs (by decide) _).symm
  change |(∫ σ, F σ * G' σ ∂ν.toMeasure) -
    ⟪(Hilbert.sample p h.entries_pos).localize (box n) (h.vector H),h.vector (fun _ => G')⟫| ≤ _
  rw [e₁]
  have hd := (((hZi.const_mul (4*T*μ)).add (hGi.const_mul (2*T/μ+2/T))).add
    (hFi.const_mul (2/T))).add (integrable_const (0:ℝ))
  refine abs_integral_le_integral_abs.trans ((integral_mono_of_nonneg (.of_forall fun w => abs_nonneg _)
    hd (.of_forall hI)).trans ((integral_affine hZi hGi hFi _ _ _ 0).trans_le ?_))
  have q₁ : 4*T*μ*s^4 = 4*s := by simp only [T,μ]; field_simp
  have q₂ : 2*T/μ + 2/T = 4*s := by simp only [T,μ]; field_simp; ring
  have q₃ : 2/T = 2*s := by simp only [T]; field_simp
  have b₁ := mul_le_mul_of_nonneg_left k₁ (show 0 ≤ 4*T*μ by positivity)
  have b₂ := mul_le_mul_of_nonneg_left k₂ (show 0 ≤ 2*T/μ+2/T by positivity)
  have b₃ := mul_le_mul_of_nonneg_left k₃ (show 0 ≤ 2/T by positivity)
  rw [q₁] at b₁
  rw [q₂] at b₂ ⊢
  rw [q₃] at b₃ ⊢
  have c₁ : M ≤ M*M' := le_mul_of_one_le_right (by linarith only [hM]) hM'
  have c₂ : M' ≤ M*M' := le_mul_of_one_le_left (by linarith only [hM']) hM
  have b₄ := mul_le_mul_of_nonneg_right (hM.trans c₁) hs.le
  have b₅ := mul_le_mul_of_nonneg_right c₁ hs.le
  have b₆ := mul_le_mul_of_nonneg_right c₂ hs.le
  linarith only [b₁,b₂,b₃,b₄,b₅,b₆]

/-- The constant depends on the support and the moments of the inner function only. -/
theorem outside_covariance (hν : IsFreeBoundaryState betaChi ν) :
    ∃ δ > (0:ℝ), ∃ c > (0:ℝ), ∀ (K : ℕ) (M : ℝ), 1 ≤ M → ∃ C > (0:ℝ),
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
      {L : ℕ} {p : Letters A} {P : Sensor A 0 L} {κ δ' : ℝ} (h : Reported ν p P κ δ') {F G : Ω → ℝ},
      δ' ≤ δ → Supported (K*(2*L+1)) F → (∫ σ, |F σ|^4 ∂ν.toMeasure) ≤ M → ∀ {n : ℕ} {B M' : ℝ},
      K+16 ≤ n → 1 ≤ M' → Test G B →
      (∀ σ τ : Ω, (∀ x ∉ region 0 L (domain n), σ x = τ x) → G σ = G τ) →
      (∫ σ, |G σ|^4 ∂ν.toMeasure) ≤ M' →
      |(∫ σ, F σ * G σ ∂ν.toMeasure) - ⟪h.vector fun _ => F,h.vector fun _ => G⟫| ≤ C*M'*exp (-(c*n)) := by
  obtain ⟨δ₁,C₁,c₁,hδ₁,hC₁,hc₁,hnear⟩ := near hν
  obtain ⟨δ₂,hδ₂,himage⟩ := image_budget hν
  obtain ⟨d₀,hd₀,hbudget⟩ := himage 1 one_pos
  obtain ⟨B₁,hB₁,hdec⟩ := power_decay 2 (show 0 < c₁/2 by positivity)
  let c₃ := c₁/16
  let c := min c₃ d₀
  have hc₃ : 0 < c₃ := by positivity
  have hc : 0 < c := lt_min hc₃ hd₀
  refine ⟨min δ₁ δ₂,lt_min hδ₁ hδ₂,c,hc,fun K M hM => ?_⟩
  obtain ⟨D₀,hD₀,hb⟩ := hbudget K M hM
  let C₃ := max 1 (C₁*exp (c₁*K)*B₁)
  have hC₃ : 1 ≤ C₃ := le_max_left _ _
  refine ⟨14*M*C₃ + 2*D₀,by positivity,?_⟩
  intro A _ _ _ _ L p P κ δ' h F G hδ' hF hF₄ n B M' hn hM' hG hG' hG₄
  have hδ₁' := hδ'.trans (min_le_left _ _)
  have b₁ := hb h (hδ'.trans (min_le_right _ _)) hF hF₄
  let vF := h.vector fun _ => F
  let vG := h.vector fun _ => G
  have n₂ : ‖vG‖ ≤ 2*M' := by
    have hl : Local 0 fun _ : Site → A => G := local_spins hG.1 hG.2
    have h₁ := (h.vector_moment hl two_pos).2
    have h₂ := moment_joint (ν := ν) P hG.1 (fun x => |x|^2) (measurable_abs.pow_const 2)
    have h₃ : lpNorm vG 2 p.toMeasure = ‖vG‖ := by
      rw [Lp.norm_def,← toReal_eLpNorm]
    rw [h₂] at h₁
    have h₄ : ‖vG‖^2 ≤ 1+M' := by
      rw [← h₃]
      refine h₁.trans ?_
      simp only [sq_abs]
      exact (second_fourth hG).trans (by linarith only [hG₄])
    nlinarith only [h₄,hM',norm_nonneg vG]
  have hsmall : P.Small n (domain n) δ₁ := fun v hv => (h.small n (by omega) v hv).trans hδ₁'
  obtain ⟨Z,⟨BZ,hBZ⟩,hZ,hZm,hcmp⟩ := hnear (h.records n) hn hsmall
  let s := C₃*exp (-(c₃*n))
  have hs : 0 < s := by positivity
  have hZs : (∫ q, Z q ∂words p n ⊗ₘ P.posterior ν n) ≤ s^4 := by
    refine hZm.trans ?_
    have h₂ := hdec n (Nat.cast_nonneg n)
    have h₁ : exp (-(c₁*((n:ℝ)-K))) ≤ exp (c₁*K)*exp (-(c₁/2*n)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have : 0 ≤ c₁*(n:ℝ) := by positivity
      linarith only [this]
    calc
      _ ≤ C₁*(1+(n:ℝ))^2*(exp (c₁*K)*exp (-(c₁/2*n))) := by gcongr
      _ = C₁*exp (c₁*K)*((1+(n:ℝ))^2*exp (-(c₁/2*n))) := by ring
      _ ≤ C₁*exp (c₁*K)*(B₁*exp (-(c₁/2/2*n))) := mul_le_mul_of_nonneg_left h₂ (by positivity)
      _ = C₁*exp (c₁*K)*B₁*exp (-(c₃*n))^4 := by
        rw [← Real.exp_natCast_mul,← mul_assoc]
        congr 2
        unfold c₃
        push_cast
        ring
      _ ≤ C₃^4*exp (-(c₃*n))^4 := mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans (le_self_pow₀ hC₃ (by norm_num))) (by positivity)
      _ = s^4 := (mul_pow ..).symm
  have h₁ := outside_word hν h hM hM' hs hF hG hG' hF₄ hG₄ (by omega : K ≤ n) hBZ hZ hZs hcmp
  have h₂ := prefix_error h.entries_pos hd₀ b₁ n
  have h₃ : |⟪vF - (Hilbert.sample p h.entries_pos).localize (box n) vF,vG⟫| ≤ D₀*exp (-(d₀*(n+1:ℕ)))*(2*M') :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul h₂ n₂ (norm_nonneg _) (by positivity))
  rw [inner_sub_left] at h₃
  have h₄ : exp (-(c₃*n)) ≤ exp (-(c*n)) := Real.exp_le_exp.mpr (neg_le_neg
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg n)))
  have h₅ : exp (-(d₀*(n+1:ℕ))) ≤ exp (-(c*n)) := by
    refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    refine mul_le_mul (min_le_right _ _) ?_ (Nat.cast_nonneg n) hd₀.le
    push_cast
    linarith only
  have h₇ := mul_le_mul_of_nonneg_left h₄ (show 0 ≤ 14*(M*M')*C₃ by positivity)
  have h₈ := mul_le_mul_of_nonneg_left h₅ (show 0 ≤ D₀*(2*M') by positivity)
  have k₁ := abs_sub_le (∫ σ, F σ * G σ ∂ν.toMeasure)
    ⟪(Hilbert.sample p h.entries_pos).localize (box n) vF,vG⟫ ⟪vF,vG⟫
  rw [abs_sub_comm] at h₃
  unfold s at h₁
  linarith only [k₁,h₁,h₃,h₇,h₈]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact
end
