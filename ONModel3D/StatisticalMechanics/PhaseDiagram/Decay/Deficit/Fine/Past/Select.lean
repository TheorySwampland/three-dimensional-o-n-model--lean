module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Past.Box
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Attain
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Small.Rows

/-! Choose the dual observable separately after applying each row of the table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Past

open Finset MeasureTheory Cumulant

variable {r k q n R g : ℕ} {D U : Finset (Fin r)} {o : Site} {d : Fin r → ℕ}
  {H : Fin r → Site → Site → ℝ} {b β ρ : ℝ} {p : ℤ} {x z : Fin r → Site}
  {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}

variable {F G : SpinConfiguration N → ℝ} {u : Fin r → Site}

theorem select (hq : 2 ≤ q) (ht : Tame F)
    (he : condExp (past N p) ν.toMeasure F =ᵐ[ν.toMeasure] G) :
    ∃ Z, (Dual ν.toMeasure q Z ∧ Measurable[past N p] Z) ∧
      root ν.toMeasure q G = ∫ σ, Z σ * F σ ∂ν.toMeasure := by
  let Y := condExp (past N p) ν.toMeasure F
  obtain ⟨B,hB⟩ := ht.2
  have h₀ := (abs_nonneg _).trans (hB ν.toMeasure.nonempty_of_neZero.some)
  have hb : ∀ᵐ σ ∂ν.toMeasure, |Y σ| ≤ B :=
    ae_bdd_abs_condExp_of_ae_bdd_abs (.of_forall hB)
  have hy : Measurable[past N p] (clip B Y) :=
    measurable_const.max (stronglyMeasurable_condExp.measurable.min measurable_const)
  have ht' : Tame (clip B Y) :=
    ⟨hy.mono (Screen.past_le p) le_rfl,B,abs_clip_le_cut h₀ _⟩
  have he' : clip B Y =ᵐ[ν.toMeasure] Y := by
    filter_upwards [hb] with σ hσ
    obtain ⟨h₁,h₂⟩ := abs_le.mp hσ
    rw [clip,min_eq_left h₂,max_eq_right h₁]
  obtain ⟨Z,hm,hz,hr⟩ := attain (μ := ν.toMeasure) hq ht'
  have hv := hm _ hy
  refine ⟨Z,⟨hz,hv⟩,?_⟩
  calc
    _ = root ν.toMeasure q (clip B Y) := by
      unfold root
      refine congrArg (· ^ (1/(q:ℝ))) (integral_congr_ae ?_)
      filter_upwards [he'.trans he] with σ hσ
      rw [hσ]
    _ = _ := hr
    _ = ∫ σ, Y σ * Z σ ∂ν.toMeasure := by
      apply integral_congr_ae
      filter_upwards [he'] with σ hσ
      rw [hσ,mul_comm]
    _ = ∫ σ, F σ * Z σ ∂ν.toMeasure := (Stiffness.Markov.integral_mul_condExp
      (U := Stiffness.Markov.lower 0 p) ht.integrable hv.stronglyMeasurable
        (ht.mul hz.tame).integrable).symm
    _ = _ := integral_congr_ae (.of_forall fun σ => mul_comm _ _)

open Mirror.Small (reading prediction reading_continuous cond_rows)

theorem linear {Z : SpinConfiguration N → ℝ} (hz : Tame Z) :
    (∫ σ, Z σ * reading i j ν R u d H x σ ∂ν.toMeasure) = rows u d H (tested i j ν R Z) x := by
  simp only [reading,rows,mul_sum]
  rw [integral_finsetSum]
  · refine sum_congr rfl fun y _ => ?_
    simp only [tested,← integral_const_mul]
    exact integral_congr_ae (.of_forall fun σ => mul_left_comm _ _ _)
  intro y _
  exact (hz.mul ((Tame.const _).mul (tame_continuous (Mirror.appell_continuous y)))).integrable

theorem select_row (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N))
    (R : ℕ) (p : ℤ) (u : Fin r → Site) (d : Fin r → ℕ) (H : Fin r → Site → Site → ℝ)
    (hq : 2 ≤ q) (x : Fin r → Site) :
    ∃ Z, (Dual ν.toMeasure q Z ∧ Measurable[past N p] Z) ∧
      root ν.toMeasure q (prediction i j ν R p u d H x) = rows u d H (tested i j ν R Z) x := by
  obtain ⟨Z,hz,he⟩ := select hq (tame_continuous reading_continuous)
    (cond_rows (i := i) (j := j) (ν := ν) (R := R) (u := u) (d := d) (H := H) p x)
  exact ⟨Z,hz,he.trans (linear hz.1.tame)⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Past
end
