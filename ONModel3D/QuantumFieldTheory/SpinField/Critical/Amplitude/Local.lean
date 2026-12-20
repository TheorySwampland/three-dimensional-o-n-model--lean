module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude.Change
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement.Consistency

/-! Sum over the exterior sign assignments in a larger region. The
outside weight does not depend on the inner amplitudes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin
open AxialComparison
open scoped unitInterval

open Sign (Assignment)
open Replacement (exchange exchange_involutive signAt abs_signAt)

variable {D Λ : Finset Site} {β : ℝ} {ρ c d : Site → ℝ} {u v : ↥D → I}

def outside (β : ℝ) (D : Finset Site) (c : Site → ℝ) (b : Assignment Λ) : ℝ :=
  Real.exp (β * energy (incidentBonds Λ \ incidentBonds D) (value c b))

theorem value_exchange (h : D ⊆ Λ) (ρ c : Site → ℝ) (u : ↥D → I)
    (b : Assignment Λ) (a : Assignment D) :
    value (profile ρ c u) (exchange h (b,a)).1 = value (profile ρ (value c b) u) a := by
  funext x
  by_cases hx : x ∈ D
  · simp only [value,profile_in _ _ _ hx,signAt,dite_eq_left (h hx),dite_eq_left hx,exchange]
  · by_cases hy : x ∈ Λ
    · simp only [value,profile_out _ _ _ hx,signAt,dite_eq_left hy,dite_eq_right hx,
        exchange,mul_one]
    · simp only [value,profile_out _ _ _ hx,signAt,dite_eq_right hy,dite_eq_right hx,mul_one]

theorem energy_outside {f g : Site → ℝ} (h : ∀ x ∉ D, f x = g x) :
    energy (incidentBonds Λ \ incidentBonds D) f = energy (incidentBonds Λ \ incidentBonds D) g := by
  refine Finset.sum_congr rfl fun e he => ?_
  have hn := (Finset.mem_sdiff.mp he).2
  rw [mem_incident,not_or] at hn
  rw [h _ hn.1,h _ hn.2]

theorem w_exchange (h : D ⊆ Λ) (β : ℝ) (ρ c : Site → ℝ) (u : ↥D → I)
    (b : Assignment Λ) (a : Assignment D) :
    w β (profile ρ c u) (exchange h (b,a)).1 =
      outside β D c b * w β (profile ρ (value c b) u) a := by
  have hd : ∀ x ∉ D, value (profile ρ (value c b) u) a x = value c b x := by
    intro x hx
    rw [value,profile_out _ _ _ hx,signAt,dite_eq_right hx,mul_one]
  rw [w,w,outside,value_exchange,← Real.exp_add,← mul_add,← energy_outside hd,
    energy,energy,energy,Finset.sum_sdiff (incident_mono h)]

theorem mass_local (h : D ⊆ Λ) (β : ℝ) (ρ c : Site → ℝ) (u : ↥D → I) :
    (Fintype.card (Assignment D) : ℝ) * mass β Λ (profile ρ c u) =
      ∑ b : Assignment Λ, outside β D c b * mass β D (profile ρ (value c b) u) := by
  let F (p : Assignment Λ × Assignment D) := w β (profile ρ c u) p.1
  calc
    _ = ∑ p, F p := by
      simp only [F,Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
        mass,Finset.mul_sum]
    _ = ∑ p, F (exchange h p) := (Equiv.sum_comp (exchange_involutive h).toPerm F).symm
    _ = _ := by
      simp only [F,Fintype.sum_prod_type,w_exchange h,mass,Finset.mul_sum]

theorem mass_cut (h : D ⊆ Λ) (β : ℝ) (ρ : Site → ℝ) (u : ↥D → I) :
    (Fintype.card (Assignment D) : ℝ) * mass β Λ (profile ρ 0 u) =
      (Fintype.card (Assignment Λ) : ℝ) * mass β D (profile ρ 0 u) := by
  have hv (b : Assignment Λ) : value 0 b = 0 := by ext; simp [value]
  rw [mass_local h]
  simp [outside,hv,energy]

theorem aligned_ratio (h : D ⊆ Λ) (hb : 0 ≤ β) (hρ : 0 ≤ ρ)
    (hc : ∀ x ∉ D, |c x| ≤ d x) (hu : u ≤ v) :
    mass β Λ (profile ρ c v) * mass β D (profile ρ d u) ≤
      mass β Λ (profile ρ c u) * mass β D (profile ρ d v) := by
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (Fintype.card_pos (α := Assignment D)) :
    (0 : ℝ) < _)
  rw [← mul_assoc,← mul_assoc _ (mass β Λ (profile ρ c u)),mass_local h,mass_local h,
    Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_le_sum fun b _ => ?_
  have he (x : Site) (hx : x ∉ D) : |value c b x| ≤ d x := by
    rw [value,abs_mul,abs_signAt,mul_one]
    exact hc x hx
  rw [mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (signed_profile_ratio hb hρ he hu) (Real.exp_pos _).le

theorem free_ratio (h : D ⊆ Λ) (hb : 0 ≤ β) (hρ : 0 ≤ ρ)
    (hc : 0 ≤ c) (hu : u ≤ v) :
    mass β Λ (profile ρ c u) * mass β D (profile ρ 0 v) ≤
      mass β Λ (profile ρ c v) * mass β D (profile ρ 0 u) := by
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (Fintype.card_pos (α := Assignment Λ)) :
    (0 : ℝ) < _)
  rw [mul_left_comm, mul_left_comm _ (mass β Λ (profile ρ c v)),← mass_cut h,← mass_cut h,
    mul_left_comm,mul_left_comm _ (Fintype.card (Assignment D) : ℝ)]
  exact mul_le_mul_of_nonneg_left (removed_profile_ratio hb hρ hc hu Λ) (Nat.cast_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude
end
