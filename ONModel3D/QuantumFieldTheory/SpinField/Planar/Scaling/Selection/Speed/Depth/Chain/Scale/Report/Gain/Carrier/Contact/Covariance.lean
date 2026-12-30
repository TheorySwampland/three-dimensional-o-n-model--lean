module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact.Distant
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact.Limit.Canon
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Law
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Near
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Project
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Covariances of shifted local functions of the spins, compared with
the covariances of their conditional expectations given all letters. The
error is exponentially small in the shift. -/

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
open Meet.Restart (Layer.translate Layer.translate_norm)
open Stress.Fixed.Construction.Mesh.Root
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)

/-- The rate c does not depend on the support or on the moments. -/
theorem split_covariance {ν : ProbabilityMeasure Ω} (hν : IsFreeBoundaryState betaChi ν) :
    ∃ δ > (0:ℝ), ∃ c > (0:ℝ), ∀ (K : ℕ) (M : ℝ), 1 ≤ M → ∃ C > (0:ℝ),
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
      {L : ℕ} {p : Letters A} {P : Sensor A 0 L} {κ δ' : ℝ} (h : Reported ν p P κ δ') {F G : Ω → ℝ},
      δ' ≤ δ → Supported (K*(2*L+1)) F → Supported (K*(2*L+1)) G →
      (∫ σ, |F σ|^4 ∂ν.toMeasure) ≤ M → (∫ σ, |G σ|^4 ∂ν.toMeasure) ≤ M →
      ∀ (hh : Homogeneous p) (e : Site),
      |(∫ σ, F σ * G (StatisticalMechanics.shift (Block.center 0 L e) σ) ∂ν.toMeasure) -
        ⟪h.vector fun _ => F,Layer.translate hh e (h.vector fun _ => G)⟫| ≤ C*exp (-(c*‖e‖)) := by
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
  let E := 14*M*C₃ + D₀^2 + 4*M
  have hE : 0 < E := by positivity
  refine ⟨E*exp (c*(2*K+20)),by positivity,?_⟩
  intro A _ _ _ _ L p P κ δ' h F G hδ' hF hG hF₄ hG₄ hh e
  have hδ₁' := hδ'.trans (min_le_left _ _)
  have hδ₂' := hδ'.trans (min_le_right _ _)
  let vF := h.vector fun _ => F
  let vG := h.vector fun _ => G
  have b₁ := hb h hδ₂' hF hF₄
  have b₂ := hb h hδ₂' hG hG₄
  have n₁ : ‖vF‖ ≤ D₀ := norm_budget h.entries_pos (k := 1) le_rfl hd₀ b₁
  have n₂ : ‖Layer.translate hh e vG‖ ≤ D₀ := by
    refine ((MeasureTheory.Lp.compMeasurePreservingₗᵢ ℝ (Reference.shift e) _).norm_map vG).trans_le ?_
    exact norm_budget h.entries_pos (k := 1) le_rfl hd₀ b₂
  let N := ⌊‖e‖⌋₊
  have hN : (N:ℝ) ≤ ‖e‖ := Nat.floor_le (norm_nonneg e)
  have hN' : ‖e‖ < N+1 := Nat.lt_floor_add_one _
  by_cases hk : 2*K+18 ≤ N
  · let n := N-K-2
    have hn : K+16 ≤ n := by omega
    have hj : ∃ j, ((n+K+1 : ℕ):ℤ) ≤ |e j| := by
      by_contra! hh'
      have h₁ : e ∈ box (n+K) := (box_mem_iff _ _).mpr fun j => by
        have := abs_lt.mp (hh' j)
        push_cast at this ⊢
        constructor <;> omega
      have h₂ := Critical.mem_box_norm.mp h₁
      have h₃ : ((n+K : ℕ):ℝ)+1 < N := by exact_mod_cast (show n+K+1 < N by omega)
      linarith only [h₂,h₃,hN]
    obtain ⟨j,hj⟩ := hj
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
    have h₁ := beyond_box hν h hM hs hF hG hF₄ hG₄ (by omega : K ≤ n) hj hBZ hZ hZs hcmp
    have hl : Local 0 fun _ : Site → A => G := local_spins (A := A) hG.measurable hG.bounded.choose_spec
    rw [h.vector_carry hν hh hl e] at h₁
    have h₂ := prefix_error h.entries_pos hd₀ b₁ n
    have h₃ : |⟪vF - (Hilbert.sample p h.entries_pos).localize (box n) vF,Layer.translate hh e vG⟫| ≤
        D₀*exp (-(d₀*(n+1:ℕ)))*D₀ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul h₂ n₂ (norm_nonneg _) (by positivity))
    rw [inner_sub_left] at h₃
    have h₄ : exp (-(c₃*n)) ≤ exp (-(c*n)) := Real.exp_le_exp.mpr (neg_le_neg
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg n)))
    have h₅ : exp (-(d₀*(n+1:ℕ))) ≤ exp (-(c*n)) := by
      refine Real.exp_le_exp.mpr (neg_le_neg ?_)
      refine mul_le_mul (min_le_right _ _) ?_ (Nat.cast_nonneg n) hd₀.le
      push_cast
      linarith only
    have h₆ : exp (-(c*n)) ≤ exp (c*(2*K+20))*exp (-(c*‖e‖)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h₇ : (N:ℝ) = n+K+2 := by exact_mod_cast (show N = n+K+2 by omega)
      have h₈ : ‖e‖ ≤ n + (2*K+20) := by
        have := Nat.cast_nonneg (α := ℝ) K
        linarith only [hN',h₇,this]
      have h₉ := mul_le_mul_of_nonneg_left h₈ hc.le
      linarith only [h₉]
    have h₇ := mul_le_mul_of_nonneg_left h₄ (show 0 ≤ 14*M*C₃ by positivity)
    have h₈ := mul_le_mul_of_nonneg_left h₅ (show 0 ≤ D₀^2 by positivity)
    have h₉ : |(∫ σ, F σ * G (StatisticalMechanics.shift (Block.center 0 L e) σ) ∂ν.toMeasure) -
        ⟪vF,Layer.translate hh e vG⟫| ≤ E*exp (-(c*n)) := by
      have k₁ := abs_sub_le (∫ σ, F σ * G (StatisticalMechanics.shift (Block.center 0 L e) σ) ∂ν.toMeasure)
        ⟪(Hilbert.sample p h.entries_pos).localize (box n) vF,Layer.translate hh e vG⟫
        ⟪vF,Layer.translate hh e vG⟫
      rw [abs_sub_comm] at h₃
      have k₂ : 0 ≤ 4*M*exp (-(c*n)) := by positivity
      unfold E
      unfold s at h₁
      linarith only [k₁,h₁,h₃,h₇,h₈,k₂]
    refine h₉.trans ((mul_le_mul_of_nonneg_left h₆ hE.le).trans_eq ?_)
    ring
  · have ht : MeasurePreserving (StatisticalMechanics.shift (N := 2) (Block.center 0 L e)) ν.toMeasure
        ν.toMeasure := (Threshold.state_of_free hν).stationary _
    obtain ⟨BF,hBF⟩ := hF.bounded
    obtain ⟨BG,hBG⟩ := hG.bounded
    let G' : Ω → ℝ := fun σ => G (StatisticalMechanics.shift (Block.center 0 L e) σ)
    have hGt : Test G' BG := ⟨hG.measurable.comp ht.measurable,fun σ => hBG _⟩
    have hFt : Test F BF := ⟨hF.measurable,hBF⟩
    have hG' : (∫ σ, |G' σ|^4 ∂ν.toMeasure) ≤ M := by
      have h₁ := integral_map ht.measurable.aemeasurable
        (hG.measurable.abs.pow_const 4).aestronglyMeasurable (μ := ν.toMeasure)
      rw [ht.map_eq] at h₁
      exact h₁.symm.trans_le hG₄
    have hi {f : Ω → ℝ} {B : ℝ} (hf : Test f B) : Integrable (fun σ => f σ^2) ν.toMeasure :=
      Integrable.of_bound (hf.1.pow_const 2).aestronglyMeasurable (B^2) (.of_forall fun σ => by
        rw [Real.norm_eq_abs,abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hf.2 σ) 2)
    have h₁ : |∫ σ, F σ * G' σ ∂ν.toMeasure| ≤ 4*M := by
      refine abs_integral_le_integral_abs.trans ((integral_mono_of_nonneg
        (.of_forall fun σ => abs_nonneg _) ((hi hFt).add (hi hGt)) (.of_forall fun σ => ?_)).trans ?_)
      · change |F σ * G' σ| ≤ F σ^2 + G' σ^2
        rw [abs_le]
        constructor <;> nlinarith only [sq_nonneg (F σ + G' σ),sq_nonneg (F σ - G' σ)]
      · refine (integral_add (hi hFt) (hi hGt)).trans_le ?_
        have k₁ := second_fourth hFt (π := ν.toMeasure)
        have k₂ := second_fourth hGt (π := ν.toMeasure)
        linarith only [k₁,k₂,hF₄,hG',hM]
    have h₂ : |⟪vF,Layer.translate hh e vG⟫| ≤ D₀^2 := by
      rw [sq]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul n₁ n₂ (norm_nonneg _) hD₀.le)
    have h₃ : 1 ≤ exp (c*(2*K+20))*exp (-(c*‖e‖)) := by
      rw [← Real.exp_add]
      refine Real.one_le_exp ?_
      have h₄ : (N:ℝ)+1 ≤ 2*K+20 := by exact_mod_cast (show N+1 ≤ 2*K+20 by omega)
      have h₅ := mul_le_mul_of_nonneg_left (hN'.le.trans h₄) hc.le
      linarith only [h₅]
    refine (abs_sub _ _).trans ((add_le_add h₁ h₂).trans ?_)
    have h₄ : 4*M + D₀^2 ≤ E := by
      unfold E
      have : 0 ≤ 14*M*C₃ := by positivity
      linarith only [this]
    refine h₄.trans ?_
    rw [mul_assoc]
    exact le_mul_of_one_le_right hE.le h₃

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact
end
