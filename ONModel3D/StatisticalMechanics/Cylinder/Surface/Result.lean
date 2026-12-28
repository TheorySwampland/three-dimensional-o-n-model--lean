module

public import ONModel3D.StatisticalMechanics.Cylinder.Surface.Update
public import ONModel3D.StatisticalMechanics.Cylinder.Surface.Compare

/-! Transfer a nonnegative local test from the periodic field to any zero-field Gibbs state at subvolume cost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Surface

open Filter MeasureTheory PhaseDiagram
open scoped InnerProductSpace
open QuantumFieldTheory.SpinField.Critical
open Activation (total fieldLaw)
open Real (exp)
open scoped Classical

variable {N : ℕ+} {β h κ : ℝ} {π : ProbabilityMeasure (SpinConfiguration N)}
  {T : Type} [AddCommGroup T] [Fintype T] {p : Site →+ T} {R : ℕ} {Λ : Finset Site}

open Pressure (box_card box_succ)

theorem volume (hR : 1 ≤ R) : ((box (R+1)).card : ℝ) ≤ 125 * (R:ℝ)^3 := by
  have h : (1:ℝ) ≤ R := by exact_mod_cast hR
  rw [box_card]
  push_cast
  refine (pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 2 * (R+1 : ℝ) + 1)
    (show 2*((R:ℝ)+1)+1 ≤ 5*R by linarith) 3).trans_eq ?_
  ring

theorem shell (hR : 1 ≤ R) : ((box (R+1) \ box R).card : ℝ) ≤ 100 * (R:ℝ)^2 := by
  have h : (1:ℝ) ≤ R := by exact_mod_cast hR
  rw [Finset.card_sdiff_of_subset (box_succ _),
    Nat.cast_sub (Finset.card_le_card (box_succ _)), box_card, box_card]
  push_cast
  nlinarith only [h, sq_nonneg ((R:ℝ)-1)]

theorem cost (hκ : 0 < κ) (hR : 1 ≤ R) (hr : 50000 * |β| / κ ≤ R)
    (hu : h ≤ κ/1000) :
    2 * (h * (box (R+1)).card) + 248 * |β| * ((box (R+1) \ box R).card : ℝ) ≤
      κ * (R:ℝ)^3 := by
  have hc := mul_le_mul hu (volume hR) (Nat.cast_nonneg _)
    (by positivity : 0 ≤ κ / 1000)
  have hs := mul_le_mul_of_nonneg_left (shell hR) (by positivity : 0 ≤ 248 * |β|)
  have hf := mul_le_mul_of_nonneg_right ((div_le_iff₀ hκ).mp hr) (sq_nonneg (R:ℝ))
  linarith only [hc, hs, hf, mul_nonneg hκ.le (pow_nonneg (Nat.cast_nonneg R) 3)]

theorem transfer (hβ : 0 < β) (hπ : IsGibbsState β π) (hκ : 0 < κ) :
    Transfer β π κ := by
  obtain ⟨n,hn⟩ := exists_nat_gt (50000 * β / κ)
  refine ⟨n+1,fun R hR T _ _ p hp h hh hu F hc hf hd => ?_⟩
  have hr : 50000 * |β| / κ ≤ R := by
    rw [abs_of_pos hβ]
    exact hn.le.trans (by exact_mod_cast (show n ≤ R by omega))
  have hi := hp.mono (show (neighborhood (box (R+1)) : Set Site) ⊆ box (R+2) from
    Activation.neighborhood_box (R+1))
  have hw := resamples N β h hi
  have hl : DependsOn F (box (R+1) : Set Site) := by
    intro σ τ he
    exact hd σ τ fun x hx => he x (box_succ R hx)
  have ht := Infrared.integral_le_of_resamplesWindow R hw (resamplesWindow_of_gibbs hπ _) hc hf hl
  rw [integral_periodLaw p _ hc] at ht
  have hm := compare β hh p (box (R+1)) (hc.comp (continuous_extendPeriod N p))
    (fun σ => hf (extendPeriod p σ))
  refine hm.trans ((mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le).trans ?_)
  rw [← mul_assoc, ← Real.exp_add]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (cost hκ (by omega) hr hu))
    (integral_nonneg hf)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Surface
end
