module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Thin.Truncate

/-! Separated translations on the intermediate plane. The gap is measured in the doubled normal coordinate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Thin

open Finset MeasureTheory Cumulant
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {p a : ℤ} {x z o : Site} {q t k l d n w R s : ℕ} {β ρ b B m : ℝ}
  {Z F : SpinConfiguration N → ℝ} {H : Site → Site → ℝ} {γ : Site → ℝ}

open CenterPlane Stiffness.Markov
open Table.Smooth (box)

def action (s : ℕ) (γ f : Site → ℝ) : ℝ := ∑ z ∈ box s, γ z * f z

theorem action_le {f : Site → ℝ} (h : Source.Cancels s l m γ) (hb : 0 ≤ B)
    (hf : ∀ z ∈ box s, |f z| ≤ B) : |action s γ f| ≤ m * B := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun z hz => ?_).trans
    ((sum_mul _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right h.mass hb)))
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hf _ hz) (abs_nonneg _)

theorem action_sub (f g : Site → ℝ) :
    action s γ f - action s γ g = action s γ (fun z => f z - g z) := by
  simp [action,mul_sub,sum_sub_distrib]

def pair (ν : ProbabilityMeasure (SpinConfiguration N)) (Z F : SpinConfiguration N → ℝ)
    (z : Site) : ℝ := ∫ σ, Z σ * F (Model.move z σ) ∂ν.toMeasure

theorem action_eq (hr : IsReflectionPositiveState ν.toMeasure) (hz : Tame Z) (hf : Tame F) :
    action s γ (pair ν Z F) =
      ∫ σ, Z σ * (Source.moved s γ F σ * 1) ∂ν.toMeasure := by
  simp only [Source.moved_apply,mul_one,mul_sum]
  change _ = ∫ σ, ∑ z ∈ box s, Z σ * (γ z * F (Model.move z σ)) ∂ν.toMeasure
  rw [integral_finsetSum _ fun z _ => (hz.mul
    ((Tame.const (γ z)).mul (move_tame hr hf z))).integrable]
  refine sum_congr rfl fun z _ => ?_
  rw [pair,← integral_const_mul]
  exact integral_congr_ae (.of_forall fun σ => mul_left_comm _ _ _)

theorem separated (hr : IsReflectionPositiveState ν.toMeasure)
    (hz : Measurable[past N p] Z) (hf : Measurable[observed N (level 0 a)] F)
    {A : ℝ} (hA : ∀ σ, |Z σ| ≤ A) (hB : ∀ σ, |F σ| ≤ B)
    (hw : 1 ≤ w) (hp : 2*p + w ≤ 2*a) (hl : 1 ≤ l) (hc : Source.Cancels s l m γ) :
    |action s γ (pair ν Z F)| ≤ m * (Source.gain*s/w)^l * (B * (A * 1)) := by
  have hz' : Measurable Z := hz.mono (Screen.past_le p) le_rfl
  have hf' : Measurable F := hf.mono (observed_le _ _) le_rfl
  rw [action_eq hr ⟨hz',A,hA⟩ ⟨hf',B,hB⟩]
  refine Source.separated hr (Source.steep_axis hr 0) (a := 2*a) (b := 2*a) le_rfl
    hf' ?_ hB hz' ?_ hA measurable_const (fun _ _ _ => rfl)
      (fun _ => (abs_one (α := ℝ)).le) hc hl hw
  · exact (dependsOn_of_observed hf).mono fun y hy => by
      change y 0 = a at hy
      change 2*a ≤ 2*y 0 ∧ 2*y 0 ≤ 2*a
      omega
  exact (dependsOn_of_observed (U := lower 0 p) hz).mono fun y hy => by
    change y 0 ≤ p at hy
    change 2*y 0 ≤ 2*a-w
    omega

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Thin
end
