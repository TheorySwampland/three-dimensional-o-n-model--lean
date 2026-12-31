module

public import ONModel3D.StatisticalMechanics.Cylinder.Depletion.Local.Window
public import ONModel3D.StatisticalMechanics.Cylinder.Depletion.Source
import ONModel3D.StatisticalMechanics.Cylinder.Surface.Result
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Field
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity

/-! Transfer to a small field on an arbitrary finite quotient. The
single cutoff `m` controls both the minimum radius and maximum field,
so it may be shared among finitely many lengths and directions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Depletion.Local

open PhaseDiagram Stiffness Stem

open MeasureTheory Filter
open Color (amplitude)
open QuantumFieldTheory.SpinField.Critical.Activation (stationary_fieldLaw)

variable {N : ℕ+} {β τ K w : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {b : Fin N} {d : ℕ} {k : Fin 3}

def AtField (β τ K w : ℝ) (b : Fin N) (d : ℕ) (k : Fin 3) (m : ℕ) : Prop :=
  ∀ n : ℕ, m ≤ n → ∀ {I : Type} [AddCommGroup I] [Fintype I] (p : Site →+ I),
    Set.InjOn p (box (5*n+2) : Set Site) → ∀ h : ℝ, 0 < h → h ≤ 1 / ((m:ℝ)+1) →
    ∀ i : I, (∫ σ, excess β (2*(τ*n)) n d k p i w (fun x => |(σ x).val b|)
      ∂Ghost.law N β p h) ≤ Real.exp (-K*n)

theorem field_estimate (hβ : 0 < β) (hν : IsGibbsState β ν) (hτ : 0 < τ) (K : ℝ) (hw : 0 ≤ w)
    (hc : Controlled β ν (ExternalField.unit b).val d k w) :
    ∀ᶠ m in atTop, AtField β τ K w b d k m := by
  obtain ⟨κ,hκ,n₀,h₀⟩ := hc.tail hw
  obtain ⟨R₀,hs⟩ := Surface.transfer hβ hν hκ
  have hsmall := tendsto_one_div_add_atTop_nhds_zero_nat.eventually_lt_const
    (show 0 < κ/1000 by positivity)
  filter_upwards [hsmall,eventually_ge_atTop n₀,eventually_ge_atTop R₀,eventually_ge_atTop d,
    eventually_ge_atTop 1,eventually_ge_atTop ⌈(K + 21 + 6*τ)/κ⌉₊] with m hm hmn hmR hmd hm₁ hmK
  intro n hn I _ _ p hp h hh hu i
  let t := 2*(τ*n)
  let u := (ExternalField.unit b).val
  let F (σ : SpinConfiguration N) := max (bill β t n d k (amplitude u σ) - w * (box (3*n)).card) 0
  have hF : Continuous F :=
    (((continuous_bill β t n d k).comp (Color.continuous_amplitude u)).sub
      continuous_const).max continuous_const
  have hd : d ≤ n := hmd.trans hn
  have hdep (σ ρ : SpinConfiguration N) (he : ∀ x ∈ box (5*n), σ x = ρ x) : F σ = F ρ := by
    have ha : ∀ x ∈ box (5*n), amplitude u σ x = amplitude u ρ x := by
      intro x hx
      rw [amplitude,amplitude,he x hx]
    unfold F
    rw [bill_congr hd ha]
  have htransfer := hs (5*n) (by omega) p hp hh.le (hu.trans hm.le) F hF
    (fun _ => le_max_right _ _) hdep
  have hshift := (stationary_fieldLaw β p (0 : Fin N) h).integral_shift i
    (hF.comp (continuous_extendPeriod N p))
  have he (σ : I → Spin N) : excess β (2*(τ*n)) n d k p i w (fun x => |(σ x).val b|) =
      F (extendPeriod p (torusShift i σ)) := by
    have ha : amplitude u (extendPeriod p (torusShift i σ)) = read p i (fun x => |(σ x).val b|) := by
      funext x
      simp [amplitude,u,ExternalField.unit,EuclideanSpace.inner_single_left,extendPeriod,torusShift,read]
    unfold excess F
    rw [ha]
  simp only [he]
  have htail := h₀ n (hmn.trans hn) t (by unfold t; positivity)
  refine hshift.le.trans (htransfer.trans ((mul_le_mul_of_nonneg_left htail
    (Real.exp_pos _).le).trans (window_bound hκ hτ (hm₁.trans hn) ?_)))
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (hmK.trans hn))

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Depletion.Local
end
