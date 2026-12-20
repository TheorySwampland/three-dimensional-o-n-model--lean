module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement.SignDLR

/-! Consistency of sign updates on nested finite regions, by swapping
the two inner sign assignments. Only bonds incident on the inner
region can change their energy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Sign
open scoped Topology InnerProductSpace NNReal

variable {N : ℕ+} {β : ℝ} {μ ν : ProbabilityMeasure (SpinConfiguration N)}
  {Λ Ω S : Finset Site} {u : Spin N} {σ τ : SpinConfiguration N}

open Pressure (energy energy_apply)

def exchange (h : Λ ⊆ Ω) (p : Assignment Ω × Assignment Λ) :
    Assignment Ω × Assignment Λ :=
  (fun i => if hi : i.val ∈ Λ then p.2 ⟨i.val,hi⟩ else p.1 i,
   fun i => p.1 ⟨i.val,h i.property⟩)

theorem exchange_involutive (h : Λ ⊆ Ω) : Function.Involutive (exchange h) := by
  rintro ⟨b,c⟩
  apply Prod.ext
  · funext i
    by_cases hi : i.val ∈ Λ <;> simp [exchange,hi]
  · funext i
    simp [exchange]

theorem exchange_assign (h : Λ ⊆ Ω) (u : Spin N) (σ : SpinConfiguration N)
    (p : Assignment Ω × Assignment Λ) :
    assign u σ (exchange h p).1 = assign u (assign u σ p.1) p.2 := by
  funext x
  by_cases hx : x ∈ Λ
  · rw [assign_in _ _ _ (h hx),assign_in _ _ _ hx,assign_in _ _ _ (h hx),upper_sign]
    simp only [exchange,dite_eq_left hx]
  · rw [assign_out _ _ _ hx]
    by_cases hy : x ∈ Ω
    · rw [assign_in _ _ _ hy,assign_in _ _ _ hy]
      simp only [exchange,dite_eq_right hx]
    · rw [assign_out _ _ _ hy,assign_out _ _ _ hy]

theorem exchange_reverse (h : Λ ⊆ Ω) (u : Spin N) (σ : SpinConfiguration N)
    (p : Assignment Ω × Assignment Λ) :
    assign u (assign u σ (exchange h p).1) (exchange h p).2 = assign u σ p.1 := by
  rw [← exchange_assign h,exchange_involutive h p]

theorem energy_difference (h : Λ ⊆ Ω) (u : Spin N) (σ : SpinConfiguration N)
    (b : Assignment Λ) :
    energy N (incidentBonds Ω) σ + energy N (incidentBonds Λ) (assign u σ b) =
    energy N (incidentBonds Ω) (assign u σ b) + energy N (incidentBonds Λ) σ := by
  have he : energy N (incidentBonds Ω \ incidentBonds Λ) σ =
      energy N (incidentBonds Ω \ incidentBonds Λ) (assign u σ b) := by
    rw [energy_apply,energy_apply]
    apply Finset.sum_congr rfl
    intro e he
    have hn := (Finset.mem_sdiff.mp he).2
    rw [mem_incident,not_or] at hn
    rw [bondValue_apply,bondValue_apply,assign_out _ _ _ hn.1,assign_out _ _ _ hn.2]
  have hs (τ : SpinConfiguration N) : energy N (incidentBonds Ω) τ =
      energy N (incidentBonds Ω \ incidentBonds Λ) τ + energy N (incidentBonds Λ) τ := by
    simp only [energy_apply,Finset.sum_sdiff (incident_mono h)]
  rw [hs,hs (assign u σ b),he,add_right_comm]

theorem exchange_chance (h : Λ ⊆ Ω) (u : Spin N) (β : ℝ) (σ : SpinConfiguration N)
    (p : Assignment Ω × Assignment Λ) :
    chance u β (assign u σ (exchange h p).1) (exchange h p).2 * chance u β σ (exchange h p).1 =
    chance u β (assign u σ p.1) p.2 * chance u β σ p.1 := by
  simp only [chance,div_mul_div_comm]
  rw [exchange_assign h (p := p),mass_assign]
  congr 1
  simp only [factor_energy,assign_twice,← Real.exp_add,← mul_add]
  have hr := exchange_reverse h u σ p
  rw [exchange_assign h,assign_twice] at hr
  rw [hr,exchange_assign h,add_comm,add_comm (energy N (incidentBonds Λ) (assign _ _ _))]
  exact congrArg (fun a => Real.exp (β*a)) (energy_difference h u (assign u σ p.1) p.2).symm

theorem update_consistent (h : Λ ⊆ Ω) (u : Spin N) (β : ℝ)
    (F : SpinConfiguration N → ℝ) (σ : SpinConfiguration N) :
    update u β Ω (update u β Λ F) σ = update u β Ω F σ := by
  let G (p : Assignment Ω × Assignment Λ) :=
    F (assign u (assign u σ p.1) p.2) *
      (chance u β (assign u σ p.1) p.2 * chance u β σ p.1)
  calc
    _ = ∑ p, G p := by
      simp only [G,Fintype.sum_prod_type,update,Finset.sum_mul,mul_assoc]
    _ = ∑ p, G (exchange h p) := (Equiv.sum_comp (exchange_involutive h).toPerm G).symm
    _ = _ := by
      simp only [G,exchange_reverse,exchange_chance,Fintype.sum_prod_type,← Finset.mul_sum,
        ← Finset.sum_mul,sum_chance,one_mul,update]

theorem plus_consistent (h : Λ ⊆ Ω) (u : Spin N) (β : ℝ)
    (F : SpinConfiguration N → ℝ) (σ : SpinConfiguration N) :
    plus u β Ω (update u β Λ F) σ = plus u β Ω F σ :=
  update_consistent h u β F (positive u σ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement
end
