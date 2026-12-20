module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude.Ratio

/-! The change of the finite sign partition is an expectation under
the signs at the original amplitude. Its test reads only the one-step
neighborhood of the modified region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin
open AxialComparison
open scoped unitInterval

open Sign (Assignment)
open Replacement (signAt abs_signAt)

variable {D Λ : Finset Site} {β : ℝ} {z y z' y' : Site → ℝ}

def prob (β : ℝ) (z : Site → ℝ) (b : Assignment Λ) : ℝ :=
  w β z b / mass β Λ z

theorem prob_pos (β : ℝ) (z : Site → ℝ) (b : Assignment Λ) : 0 < prob β z b :=
  div_pos (w_pos _ _ _) (mass_pos _ _ _)

theorem sum_prob (β : ℝ) (Λ : Finset Site) (z : Site → ℝ) :
    ∑ b : Assignment Λ, prob β z b = 1 := by
  simp only [prob,← Finset.sum_div]
  exact div_self (mass_pos β Λ z).ne'

def reweight (β : ℝ) (D : Finset Site) (z y : Site → ℝ) (b : Assignment Λ) : ℝ :=
  Real.exp (β * (energy (incidentBonds D) (value y b) - energy (incidentBonds D) (value z b)))

def cost (β : ℝ) (D : Finset Site) : ℝ :=
  Real.exp (|β| * (2 * (incidentBonds D).card))

theorem cost_pos (β : ℝ) (D : Finset Site) : 0 < cost β D := Real.exp_pos _

theorem energy_congr {f g : Site → ℝ} (h : ∀ x ∈ neighborhood D, f x = g x) :
    energy (incidentBonds D) f = energy (incidentBonds D) g := by
  refine Finset.sum_congr rfl fun _ he => ?_
  rw [h _ (endpoints_mem he).1,h _ (endpoints_mem he).2]

theorem reweight_congr (β : ℝ) (b : Assignment Λ)
    (hz : ∀ x ∈ neighborhood D, z x = z' x) (hy : ∀ x ∈ neighborhood D, y x = y' x) :
    reweight β D z y b = reweight β D z' y' b := by
  have he {f g : Site → ℝ} (h : ∀ x ∈ neighborhood D, f x = g x) :
      energy (incidentBonds D) (value f b) = energy (incidentBonds D) (value g b) :=
    energy_congr fun x hx => congrArg (· * signAt b x) (h x hx)
  rw [reweight,reweight,he hz,he hy]

theorem reweight_local (β : ℝ) (D Λ : Finset Site) (z y : Site → ℝ) :
    DependsOn (reweight (Λ := Λ) β D z y) (Subtype.val ⁻¹' (neighborhood D : Set Site)) := by
  intro b a ha
  have he (f : Site → ℝ) :
      energy (incidentBonds D) (value f b) = energy (incidentBonds D) (value f a) := by
    apply energy_congr
    intro x hx
    by_cases hi : x ∈ Λ
    · simp only [value,signAt,dite_eq_left hi,ha ⟨x,hi⟩ hx]
    · simp only [value,signAt,dite_eq_right hi]
  rw [reweight,reweight,he,he z]

theorem reweight_bounds (β : ℝ) (D : Finset Site) (b : Assignment Λ)
    (hz : ∀ x, |z x| ≤ 1) (hy : ∀ x, |y x| ≤ 1) :
    (cost β D)⁻¹ ≤ reweight β D z y b ∧ reweight β D z y b ≤ cost β D := by
  have hn {f : Site → ℝ} (h : ∀ x, |f x| ≤ 1) :
      |energy (incidentBonds D) (value f b)| ≤ (incidentBonds D).card := by
    unfold energy
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ => (1:ℝ)) fun e _ => ?_).trans_eq (by simp)
    rw [abs_mul,value,value,abs_mul,abs_mul,abs_signAt,abs_signAt,mul_one,mul_one]
    exact (mul_le_of_le_one_right (abs_nonneg _) (h _)).trans (h _)
  rw [cost,reweight,← Real.exp_neg,Real.exp_le_exp,Real.exp_le_exp,← abs_le,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [two_mul]
  exact (abs_sub _ _).trans (add_le_add (hn hy) (hn hz))

theorem ratio_eq (h : D ⊆ Λ) (β : ℝ) (he : ∀ x ∉ D, z x = y x) :
    mass β Λ y / mass β Λ z =
      ∑ b : Assignment Λ, reweight β D z y b * prob β z b := by
  have hh (b : Assignment Λ) : reweight β D z y b * w β z b = w β y b := by
    have ho := energy_outside (Λ := Λ) (f := value z b) (g := value y b)
      (D := D) (fun x hx => congrArg (· * signAt b x) (he x hx))
    have hs (f : Site → ℝ) : energy (incidentBonds Λ) f =
        energy (incidentBonds Λ \ incidentBonds D) f + energy (incidentBonds D) f := by
      simp only [energy,Finset.sum_sdiff (incident_mono h)]
    rw [reweight,w,w,← Real.exp_add,hs,hs (value y b),ho]
    congr 1
    ring
  simp only [prob,← mul_div_assoc,hh,← Finset.sum_div]
  rfl

theorem ratio_bounds (h : D ⊆ Λ) (β : ℝ) (he : ∀ x ∉ D, z x = y x)
    (hz : ∀ x, |z x| ≤ 1) (hy : ∀ x, |y x| ≤ 1) :
    (cost β D)⁻¹ ≤ mass β Λ y / mass β Λ z ∧ mass β Λ y / mass β Λ z ≤ cost β D := by
  rw [ratio_eq h β he]
  have hb := fun b : Assignment Λ => reweight_bounds β D b hz hy
  constructor
  · calc
      _ = ∑ b : Assignment Λ, (cost β D)⁻¹ * prob β z b := by rw [← Finset.mul_sum,sum_prob,mul_one]
      _ ≤ _ := Finset.sum_le_sum fun b _ =>
        mul_le_mul_of_nonneg_right (hb b).1 (prob_pos _ _ _).le
  · calc
      _ ≤ ∑ b : Assignment Λ, cost β D * prob β z b := Finset.sum_le_sum fun b _ =>
        mul_le_mul_of_nonneg_right (hb b).2 (prob_pos _ _ _).le
      _ = _ := by rw [← Finset.mul_sum,sum_prob,mul_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude
end
