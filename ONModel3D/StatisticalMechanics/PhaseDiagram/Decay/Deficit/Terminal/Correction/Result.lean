module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Correction.Operator

/-! The smallness condition on thin intervals together with the projected bound
gives the ordinary difference estimates slow/fold.md (4), first line. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Correction

open Finset MeasureTheory Report Table.Partition Deficit.Subspace Filter

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
    {i j : Fin N} {A C B s w : ℝ} {p p₀ : ℤ} {R r K l : ℕ}
    {P : Protocol ↥(slab s w R) K}
    {ξ : Record K} {h : SpinConfiguration N → ℝ} {ζ : Record K → SpinConfiguration N → ℝ}

theorem late :
    ∀ᶠ r : ℕ in atTop, ∀ {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
      {i j : Fin N} {A C B s w : ℝ} {p p₀ : ℤ} {R K l : ℕ} {P : Protocol ↥(slab s w R) K}
      {ξ : Record K} {h : SpinConfiguration N → ℝ} {ζ : Record K → SpinConfiguration N → ℝ},
    Setting β ν i j → 1 ≤ unit i j ν R → Region s w A R r p → Prior i j ν A C R r →
    Weight ζ → Density P (signal i j _) ν.toMeasure l ξ ζ h →
      let E := after P (signal i j _) ν.toMeasure l ξ
      let F := passing P (signal i j _) ν.toMeasure l ξ ζ
      let H := denseMean P (signal i j _) ν.toMeasure l ξ h
      let V := core (slab s w R) A R r p
      let Q := scaled i j ν R V
      Projected i j ν A R r p B E F → p₀ ≤ max 0 p →
      LowSmall H (scaled i j ν R (slab s w R)) p₀ R r A →
        Ordinary r (state ν.toMeasure) E H Q ∧ CoreSmall r H Q := by
  filter_upwards [Contract.tested,Screen.late_power 2
    (by norm_num : (0:ℝ) < 0.01)] with r ht hr
  intro N β ν i j A C B s w p p₀ R K l P ξ h ζ hset hY hh hz hζ hd E F H V Q hp hpc hlo
  have hc : CoreSmall r H Q := core_small (Q := signalAt i j ν R) hh hpc hlo
  have hq := (Screen.signal_bounded hset (slab s w R)).regular ν.toMeasure
  have hlin : LinearOn H Q := dense_linear hd hq
    (fun x => (Mirror.signal_continuous i j ν R x.val).aestronglyMeasurable)
    (fun x => signal_one hset hY x.val)
  have hh' := hh.large
  have he : 2 ≤ (r:ℝ)^(0.01:ℝ) := by simpa using hr
  have h₁ := ht hset hY hh hz hζ hd hp
  let u := fun x => E (Q x)
  exact ⟨ordinary (by omega) he hlin (dense_one hd) h₁
    (small_op (core_zero hset hh hz) hc (by omega) u),hc⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Correction
end
