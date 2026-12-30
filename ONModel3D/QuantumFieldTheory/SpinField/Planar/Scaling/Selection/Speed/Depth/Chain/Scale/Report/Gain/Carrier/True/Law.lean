module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Gauge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Prior
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Cell
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The true potential of one report. After subtraction of a translation
difference the corner combinations have common moments as soon as the
averaged reading of the spins has them. The subtracted function depends
on the width of the cells and not on the report. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open Filter Function MeasureTheory StatisticalMechanics NonGaussian Reference
open Meet.Reading (Hilbert)
open Recovery.Letter (Sensor)
open Spin (joint)
open Real (exp)
open scoped Classical ENNReal Topology
local notation "Ω" => SpinConfiguration 2

section
variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {L : ℕ} {ν : ProbabilityMeasure Ω} {P : Sensor A 0 L} {k : ℕ}

/-- The size of a function of the spins alone. -/
theorem extent_spins {F : Ω → ℝ} (hF : Measurable F) :
    extent P ν k (fun _ : Site → A => F) = lpNorm F k ν.toMeasure := by
  have h := Spin.hidden (U := reader P) (μ := ν)
  unfold extent
  rw [← toReal_eLpNorm,← toReal_eLpNorm]
  exact congrArg ENNReal.toReal (eLpNorm_comp_measurePreserving hF.aestronglyMeasurable h)

theorem extent_bounded {N : ℕ} {F : (Site → A) → Ω → ℝ} [Nonempty A] (hF : Local N F) {B : ℝ}
    (hB : ∀ w σ, |F w σ| ≤ B) (hk : 0 < k) : extent P ν k F ≤ B := by
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB (fun _ => Classical.arbitrary A) (Stress.Fixed.exterior 0))
  refine (pow_le_pow_iff_left₀ extent_nonneg hB₀ hk.ne').mp ?_
  rw [extent_power hF hk]
  have h : Integrable (fun _ : Ω × (Site → A) => B^k) (joint (reader P) ν) := integrable_const _
  refine (integral_mono_of_nonneg (.of_forall fun q => by positivity) h (.of_forall fun q =>
    pow_le_pow_left₀ (abs_nonneg _) (hB q.2 q.1) k)).trans_eq ?_
  rw [integral_const,probReal_univ,one_smul]

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem local_spins {F : Ω → ℝ} (hF : Measurable F) {B : ℝ} (hB : ∀ σ, |F σ| ≤ B) :
    Local 0 fun _ : Site → A => F := ⟨fun _ => rfl,fun _ => hF,B,fun _ => hB⟩

end

/-- The subtracted function: a translation difference and the mean of the reading. -/
@[expose] def level (ν : ProbabilityMeasure Ω) (L : ℕ) (G : Fin 3 → Ω → ℝ) (σ : Ω) : ℝ :=
  flux (2*L+1) G σ + ∫ τ, reading L τ ∂ν.toMeasure

theorem rung_moment {ν : ProbabilityMeasure Ω} (hν : IsFreeBoundaryState betaChi ν) :
    ∃ δ₀ > (0:ℝ), ∃ G : ℕ → Fin 3 → Ω → ℝ, (∀ L, 1 ≤ L → ∀ j, Supported (9*(2*L+1)) (G L j)) ∧
    ∀ κ : ℝ, 0 < κ → κ ≤ 1 → ∀ k : ℕ, 1 ≤ k → ∀ B : ℝ, ∃ M : ℝ, 1 ≤ M ∧
      ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
        {L : ℕ} {p : Letters A} {P : Sensor A 0 L} {δ : ℝ} (_ : Reported ν p P κ δ), δ ≤ δ₀ → 1 ≤ L →
        (∫ σ, |reading L σ - ∫ τ, reading L τ ∂ν.toMeasure|^k ∂ν.toMeasure) ≤ B →
        ∀ R : ℕ, 1 ≤ R →
          (∫ q, |lift (rung P (level ν L (G L)) R) q|^k ∂joint (reader P) ν) ≤ M := by
  obtain ⟨δ₀,hδ₀,hl⟩ := ladder hν
  obtain ⟨C₃,hC₃,hcell⟩ := slack_cell hν
  choose G hG hT using hcell
  let G' (L : ℕ) : Fin 3 → Ω → ℝ := if h : 1 ≤ L then G L h else fun _ _ => 0
  have hG' (L : ℕ) (h : 1 ≤ L) : G' L = G L h := dite_eq_left h
  refine ⟨δ₀,hδ₀,G',fun L h j => by rw [hG' L h]; exact hG L h j,?_⟩
  intro κ hκ hκ' k hk B
  obtain ⟨C₁,hC₁,d,hd,h₁⟩ := hl k (by omega) κ hκ hκ'
  let Q := C₁ + 64*|Real.log κ| + C₃ k + max 1 B
  have hC₃' := hC₃ k
  have hQ : 0 ≤ Q := by positivity
  refine ⟨max 1 (Q^k),le_max_left _ _,?_⟩
  intro A _ _ _ _ L p P δ h hδ hL hB R hR
  let c := ∫ τ, reading L τ ∂ν.toMeasure
  let F (R : ℕ) := fun x : Site → A => cut P x 0 fun _ => (R:ℤ)
  let f₁ := fun (x : Site → A) (σ : Ω) => F R x σ - F 1 x σ
  let f₂ := fun (x : Site → A) (σ : Ω) => F 1 x σ - cell L σ
  let f₃ := fun σ : Ω => cell L σ - reading L σ - flux (2*L+1) (G' L) σ
  let f₄ := fun σ : Ω => reading L σ - c
  have hF (R : ℕ) : Local R (F R) := local_cut hκ h.floor hκ' fun j => ⟨by simp,le_rfl⟩
  have hs := supported_reading L
  have hf₁ : Local R f₁ := (hF R).sub ((hF 1).mono hR)
  have ht₃ : Tame ν.toMeasure C₃ f₃ := by
    have := hT L hL
    rwa [← hG' L hL] at this
  have hcm : Measurable (cell L) := by
    have h₂ : Measurable fun σ => f₃ σ + (reading L σ + flux (2*L+1) (G' L) σ) := by
      refine ht₃.measurable.add (hs.measurable.add ?_)
      unfold flux
      refine Finset.measurable_sum _ fun j _ => ?_
      have hm : Measurable (G' L j) := by
        rw [hG' L hL]
        exact (hG L hL j).measurable
      exact (hm.comp (continuous_shift _).measurable).sub hm
    have he : cell L = fun σ => f₃ σ + (reading L σ + flux (2*L+1) (G' L) σ) := funext fun σ => by
      simp only [f₃]
      ring
    rwa [he]
  have hb₂ (x : Site → A) (σ : Ω) : |f₂ x σ| ≤ 64*|Real.log κ| := by
    have := cut_cell hκ h.floor hκ' x σ
    simpa only [f₂,F,Nat.cast_one] using this
  have hf₂ : Local 1 f₂ :=
    ⟨fun hw => funext fun σ => by simp only [f₂,(hF 1).letters hw],
      fun w => ((hF 1).measurable w).sub hcm,_,hb₂⟩
  obtain ⟨B₃,hB₃⟩ := ht₃.bounded
  have hf₃ := local_spins (A := A) ht₃.measurable hB₃
  obtain ⟨B₄,hB₄⟩ := hs.bounded
  have hm₄ : Measurable f₄ := hs.measurable.sub_const c
  have hb₄ (σ : Ω) : |f₄ σ| ≤ B₄+|c| := (abs_sub _ _).trans (add_le_add (hB₄ σ) le_rfl)
  have hf₄ := local_spins (A := A) hm₄ hb₄
  have e₁ : extent P ν k f₁ ≤ C₁ := by
    have h₂ := h₁ h hδ 0 (R:ℤ) 1 R le_rfl hR
    rw [cap_full (fun j => by simp),cap_free (fun j => by simpa using hR)] at h₂
    have hc : (fun j : Fin 3 => (0:Site) j + ((1:ℕ):ℤ)) = fun _ => ((1:ℕ):ℤ) := funext fun j => by simp
    rw [hc] at h₂
    refine h₂.trans (mul_le_of_le_one_right hC₁.le (Real.exp_le_one_iff.mpr ?_))
    push_cast
    linarith only [hd]
  have e₂ : extent P ν k f₂ ≤ 64*|Real.log κ| := extent_bounded hf₂ hb₂ (by omega)
  have e₃ : extent P ν k (fun _ : Site → A => f₃) ≤ C₃ k := by
    rw [extent_spins ht₃.measurable]
    exact ht₃.size k hk
  have e₄ : extent P ν k (fun _ : Site → A => f₄) ≤ max 1 B := by
    rw [extent_spins hm₄]
    refine (pow_le_pow_iff_left₀ lpNorm_nonneg (by positivity) (show k ≠ 0 by omega)).mp ?_
    rw [lpNorm_power hm₄.aestronglyMeasurable (by omega)]
    exact (hB.trans (le_max_right _ _)).trans (le_self_pow₀ (le_max_left _ _) (by omega))
  have hr : rung P (level ν L (G' L)) R = fun x σ => f₁ x σ + (f₂ x σ + (f₃ σ + f₄ σ)) :=
    funext fun x => funext fun σ => by
      simp only [rung,level,f₁,f₂,f₃,f₄,F]
      ring
  have hloc : Local (R+1) (rung P (level ν L (G' L)) R) := by
    rw [hr]
    exact (hf₁.mono (Nat.le_succ R)).add ((hf₂.mono (by omega)).add ((hf₃.mono (Nat.zero_le _)).add
      (hf₄.mono (Nat.zero_le _))))
  rw [← extent_power hloc (show 0 < k by omega)]
  refine le_trans (pow_le_pow_left₀ extent_nonneg ?_ k) (le_max_right _ _)
  rw [hr]
  refine (extent_add hf₁ hk).trans ?_
  have a₁ := extent_add (P := P) (ν := ν) (G := fun x σ => f₃ σ + f₄ σ) hf₂ hk
  have a₂ := extent_add (P := P) (ν := ν) (G := fun _ : Site → A => f₄) hf₃ hk
  unfold Q
  linarith only [a₁,a₂,e₁,e₂,e₃,e₄]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
end
