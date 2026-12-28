module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Primitive.Terminal.Response
public import UniqueCFT.Analysis.Rigidity.Arc.Compact

/-! A common scalar reading at each finite cutoff gives one formal
series for all stationary arcs. There is no compatibility hypothesis
on the representatives at different cutoffs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Branch

open Selection.Terminal Selection.Valuation
open UniqueCFT.Rigidity.Arc (Jet linear_compact)

variable {ι : Type} {F : ι → MvPowerSeries ι ℂ} {f : Arc ι → Series}

abbrev Stationary (F : ι → MvPowerSeries ι ℂ) :=
  {a : Arc ι // IsLocalHom a ∧ ∀ i, a (F i) = 0}

def FiniteReading (F : ι → MvPowerSeries ι ℂ) (f : Arc ι → Series) : Prop :=
  ∀ n : ℕ, ∃ p : MvPowerSeries ι ℂ, ∀ a : Stationary F,
    reduction n (a.val p) = reduction n (f a.val)

private def identify : ((ι →₀ ℕ) → ℂ) →ₗ[ℂ] MvPowerSeries ι ℂ where
  toFun x d := x d
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem FiniteReading.formal [Fintype ι] (h : FiniteReading F f) :
    ∃ p : MvPowerSeries ι ℂ, ∀ a : Stationary F, a.val p = f a.val := by
  let J := ℕ × Stationary F
  let L (j : J) : ((ι →₀ ℕ) → ℂ) →ₗ[ℂ] Jet ℂ j.1 :=
    ((readJet j.1).comp j.2.val).toLinearMap.comp identify
  let b (j : J) : Jet ℂ j.1 := reduction j.1 (f j.2.val)
  have hs (j : J) : ∃ s : Finset (ι →₀ ℕ), ∀ x : (ι →₀ ℕ) → ℂ,
      (∀ i ∈ s, x i = 0) → L j x = 0 := by
    refine ⟨Jet.box ι j.1,fun x hx => ?_⟩
    have ha := j.2.property.1
    have hr := readJet_local j.1
    exact Jet.finite_reading ((readJet j.1).comp j.2.val)
      ⟨fun p hp => isUnit_of_map_unit j.2.val p (isUnit_of_map_unit (readJet j.1) _ hp)⟩
      (identify x) hx
  have hc (s : Finset J) : ∃ x : (ι →₀ ℕ) → ℂ, ∀ j ∈ s, L j x = b j := by
    obtain ⟨p,hp⟩ := h (s.sup Prod.fst)
    refine ⟨fun d => MvPowerSeries.coeff d p,fun j hj => ?_⟩
    have he := congrArg (Jet.truncate (Finset.le_sup (f := Prod.fst) hj)) (hp j.2)
    rw [Probe.truncate_reduction,Probe.truncate_reduction] at he
    exact he
  obtain ⟨x,hx⟩ := linear_compact (J := J) (V := fun j => Jet ℂ j.1) L b hs hc
  exact ⟨identify x,fun a => Probe.reduction_ext fun n => hx (n,a)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Branch
end
