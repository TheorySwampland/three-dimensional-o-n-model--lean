module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact.Split
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Law
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Near
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Project
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The covariance of two local functions of the spins at a large
distance is the covariance of their conditional expectations given all
letters, up to an exponentially small error. The rate is the same for
all supports and moments. -/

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
open Meet.Reading (event)
open Meet.Restart (Layer.translate)
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Block (region index)
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)

variable {ν : ProbabilityMeasure Ω}

theorem index_shift (L : ℕ) (e y : Site) : index 0 L (Block.center 0 L e + y) = e + index 0 L y := by
  funext j
  have hw : (2*L+1:ℤ) ≠ 0 := by positivity
  have hi (z : Site) : index 0 L z j = (z j + L)/(2*L+1) := by simp [Block.index,Block.width]
  have hc : (Block.center 0 L e + y) j = (2*L+1)*e j + y j := by simp [Block.center,Block.width]
  rw [Pi.add_apply,hi,hi,hc,show (2*(L:ℤ)+1)*e j + y j + L = (y j + L) + (2*L+1)*e j by ring,
    Int.add_mul_ediv_left _ _ hw,add_comm]

/-- A shifted local function does not see a box of cells near the origin. -/
theorem shifted_away {L K n : ℕ} {G : Ω → ℝ} (hG : Supported (K*(2*L+1)) G) {e : Site} {j : Fin 3}
    (he : ((n+K+1 : ℕ):ℤ) ≤ |e j|) {σ τ : Ω} (h : ∀ x ∉ region 0 L (domain n), σ x = τ x) :
    G (StatisticalMechanics.shift (Block.center 0 L e) σ) =
      G (StatisticalMechanics.shift (Block.center 0 L e) τ) := by
  refine (supported_centered (A := Unit) hG).spins (fun _ => ()) fun y hy => h _ fun hx => ?_
  have h₁ := (box_mem_iff _ _).mp (Block.mem_region.mp hy) j
  have h₂ := (box_mem_iff _ _).mp (Critical.Cut.box_subset (Nat.sub_le n 4) (Block.mem_region.mp hx)) j
  rw [index_shift,Pi.add_apply] at h₂
  push_cast at he
  rcases le_total 0 (e j) with h₃ | h₃
  · rw [abs_of_nonneg h₃] at he
    omega
  · rw [abs_of_nonpos h₃] at he
    omega

theorem pair_expand {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {L n : ℕ} {p : Letters A} {P : Sensor A 0 L} {κ δ : ℝ} (h : Reported ν p P κ δ)
    {H : (Site → A) → Ω → ℝ} (hH : Local n H) (S : Finset Site) (a : (↥S → A) → ℝ) :
    ⟪(Hilbert.tests p).expand S a,h.vector H⟫ =
      ∫ q, a (S.restrict (π := fun _ => A) q.2) * lift H q ∂joint (reader P) ν := by
  obtain ⟨B,hB⟩ := hH.test
  have hi : Integrable (lift H) (joint (reader P) ν) :=
    Integrable.of_bound hB.1.aestronglyMeasurable B (.of_forall hB.2)
  have hm (x : ↥S → A) : MeasurableSet (Prod.snd ⁻¹' event S x : Set (Ω × (Site → A))) :=
    measurable_snd (Meet.Reading.measurable_event S x)
  have he (q : Ω × (Site → A)) : a (S.restrict (π := fun _ => A) q.2) * lift H q =
      ∑ x, (Prod.snd ⁻¹' event S x : Set (Ω × (Site → A))).indicator (fun q => a x * lift H q) q := by
    rw [Finset.sum_eq_single (S.restrict (π := fun _ => A) q.2)]
    · exact (Set.indicator_of_mem (s := (Prod.snd ⁻¹' event S (S.restrict (π := fun _ => A) q.2) :
        Set (Ω × (Site → A)))) rfl fun q' => a (S.restrict (π := fun _ => A) q.2) * lift H q').symm
    · intro x _ hx
      refine Set.indicator_of_notMem (s := (Prod.snd ⁻¹' event S x : Set (Ω × (Site → A)))) (fun hq => hx ?_)
        (fun q => a x * lift H q)
      exact (show S.restrict (π := fun _ => A) q.2 = x from hq).symm
    · exact fun hq => absurd (Finset.mem_univ _) hq
  rw [Meet.Reading.Tests.expand,sum_inner,integral_congr_ae (.of_forall he),
    integral_finsetSum _ fun x _ => (hi.const_mul (a x)).indicator (hm x)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [real_inner_smul_left,h.word_vector hH,integral_indicator (hm x),integral_const_mul]

theorem second_fourth {X : Type} [MeasurableSpace X] {π : Measure X} [IsProbabilityMeasure π]
    {f : X → ℝ} {B : ℝ} (hf : Test f B) : (∫ x, f x^2 ∂π) ≤ 1 + ∫ x, |f x|^4 ∂π := by
  have hi : Integrable (fun x => |f x|^4) π := Integrable.of_bound (hf.1.abs.pow_const 4).aestronglyMeasurable
    (B^4) (.of_forall fun x => by
      rw [Real.norm_eq_abs,abs_pow,abs_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hf.2 x) 4)
  have h : (∫ x, (1 + |f x|^4) ∂π) = 1 + ∫ x, |f x|^4 ∂π := by
    refine (integral_add (integrable_const 1) hi).trans ?_
    rw [integral_const,probReal_univ,one_smul]
  rw [← h]
  refine integral_mono_of_nonneg (.of_forall fun x => sq_nonneg _) ((integrable_const 1).add hi)
    (.of_forall fun x => ?_)
  change f x^2 ≤ 1 + |f x|^4
  rw [← sq_abs]
  nlinarith only [sq_nonneg (|f x|^2 - 1),sq_nonneg (|f x|)]

/-- The main estimate at a distance beyond the box n. -/
theorem beyond_box (hν : IsFreeBoundaryState betaChi ν) {A : Type} [Fintype A]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] {L K n : ℕ} {p : Letters A}
    {P : Sensor A 0 L} {κ δ M s : ℝ} (h : Reported ν p P κ δ) {F G : Ω → ℝ} (hM : 1 ≤ M) (hs : 0 < s)
    (hF : Supported (K*(2*L+1)) F) (hG : Supported (K*(2*L+1)) G)
    (hF₄ : (∫ σ, |F σ|^4 ∂ν.toMeasure) ≤ M) (hG₄ : (∫ σ, |G σ|^4 ∂ν.toMeasure) ≤ M) (hn : K ≤ n)
    {e : Site} {j : Fin 3} (he : ((n+K+1 : ℕ):ℤ) ≤ |e j|) {Z : Word A n × Ω → ℝ} {BZ : ℝ} (hZ : Test Z BZ)
    (hZ₀ : ∀ q, 0 ≤ Z q) (hZm : (∫ q, Z q ∂words p n ⊗ₘ P.posterior ν n) ≤ s^4)
    (hc : ∀ (y : Word A n) (σ τ : Ω) (f : Ω → ℝ), Test f 1 → DependsOn f (region 0 L (box K) : Set Site) →
      |(∫ ξ, f ξ ∂(resample P y (domain n) σ).toMeasure) -
        ∫ ξ, f ξ ∂(resample P y (domain n) τ).toMeasure| ≤ Z (y,σ) + Z (y,τ)) :
    |(∫ σ, F σ * G (StatisticalMechanics.shift (Block.center 0 L e) σ) ∂ν.toMeasure) -
      ⟪(Hilbert.sample p h.entries_pos).localize (box n) (h.vector fun _ => F),
        h.vector (carry L e fun _ => G)⟫| ≤ 14*M*s := by
  let t := StatisticalMechanics.shift (N := 2) (Block.center 0 L e)
  have ht : MeasurePreserving t ν.toMeasure ν.toMeasure :=
    (Threshold.state_of_free hν).stationary (Block.center 0 L e)
  let G' : Ω → ℝ := fun σ => G (t σ)
  let J := joint (reader P) ν
  let r := (box n).restrict (π := fun _ => A)
  have hr : Measurable r := Finset.measurable_restrict _
  obtain ⟨BF,hBF⟩ := hF.bounded
  obtain ⟨BG,hBG⟩ := hG.bounded
  let B := max (max BF BG) BZ
  have hFt : Test F B := ⟨hF.measurable,fun σ => (hBF σ).trans ((le_max_left _ _).trans (le_max_left _ _))⟩
  have hGt : Test G' B := ⟨hG.measurable.comp ht.measurable,fun σ =>
    (hBG _).trans ((le_max_right _ _).trans (le_max_left _ _))⟩
  have hZt : Test Z B := ⟨hZ.1,fun q => (hZ.2 q).trans (le_max_right _ _)⟩
  have hB : 0 ≤ B := (abs_nonneg _).trans (hFt.2 (Stress.Fixed.exterior 0))
  let H : (Site → A) → Ω → ℝ := fun _ => F
  let a := mean P ν n H
  have hHc : Centered L K H := supported_centered hF
  have hHl : Local n H := hHc.toLocal.mono hn
  have hGl : Local 0 (carry L e fun _ : Site → A => G) := local_spins (A := A) hGt.1 hGt.2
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
      ⟪(Hilbert.sample p h.entries_pos).localize (box n) (h.vector H),h.vector (carry L e fun _ => G)⟫ =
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
      (fun σ τ hh => shifted_away hG he hh) (hZt.comp measurable_prodMk_left) (fun σ => hZ₀ _) hT hμ
        (hc (r w))
  have hZi := hfin fun y => ∫ σ, Z (y,σ) ∂P.posterior ν n y
  have hGi := hfin fun y => ∫ σ, G' σ^2 ∂P.posterior ν n y
  have hFi := hfin fun y => ∫ σ, F σ^4 ∂P.posterior ν n y
  have k₁ : (∫ w, ∫ σ, Z (r w,σ) ∂P.posterior ν n (r w) ∂p.toMeasure) ≤ s^4 := by
    rw [h.expect hZt,h.integral hZt]
    exact hZm
  have k₂ : (∫ w, ∫ σ, G' σ^2 ∂P.posterior ν n (r w) ∂p.toMeasure) ≤ 2*M := by
    rw [h.expect hG₂,hsp (hGt.1.pow_const 2)]
    refine (second_fourth hGt).trans ?_
    have : (∫ σ, |G' σ|^4 ∂ν.toMeasure) = ∫ σ, |G σ|^4 ∂ν.toMeasure := by
      have h₁ := integral_map ht.measurable.aemeasurable
        (hG.measurable.abs.pow_const 4).aestronglyMeasurable (μ := ν.toMeasure)
      rw [ht.map_eq] at h₁
      exact h₁.symm
    rw [this]
    linarith only [hG₄,hM]
  have k₃ : (∫ w, ∫ σ, F σ^4 ∂P.posterior ν n (r w) ∂p.toMeasure) ≤ M := by
    rw [h.expect hF₂,hsp (hFt.1.pow_const 4)]
    refine (integral_congr_ae (.of_forall fun σ => ?_)).trans_le hF₄
    exact (Even.pow_abs (by decide) _).symm
  change |(∫ σ, F σ * G' σ ∂ν.toMeasure) -
    ⟪(Hilbert.sample p h.entries_pos).localize (box n) (h.vector H),h.vector (carry L e fun _ => G)⟫| ≤ _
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
  have b₄ := mul_le_mul_of_nonneg_right hM hs.le
  linarith only [b₁,b₂,b₃,b₄]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact
end
