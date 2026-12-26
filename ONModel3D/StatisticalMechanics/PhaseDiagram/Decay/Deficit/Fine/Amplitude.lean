module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Schedule

/-! The simultaneous merging for the amplitudes. An extra reading may be present
in one block. Separation for the extra reading is an input for that case. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine

open Finset MeasureTheory Cumulant Cumulant.Model
open QuantumFieldTheory.SpinField.Critical (IsSpinSymmetric)
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}
  {β C : ℝ} {P : Param} {ι : Type} [DecidableEq ι] {x z : ι → Site} {E : Set Site}
  {Z : SpinConfiguration N → ℝ}

/-- At each site the two readings are the amplitudes before and after the shift. -/
def scene (P : Param) (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N))
    (hm : ∀ v, MeasurePreserving (Model.move v) ν.toMeasure ν.toMeasure)
    (x z : ι → Site) (E : Set Site) (Z : SpinConfiguration N → ℝ) :
    Choice ι (SpinConfiguration N) ν.toMeasure where
  base := { tower P i j ν hm x ∅ Z with extraField := sites E }
  frame U := frame P (shifted x z U) ∅
  first k := amp i j (x k)
  other k := amp i j (x k + z k)

variable {hm : ∀ v, MeasurePreserving (Model.move v) ν.toMeasure ν.toMeasure}

theorem view_zero (hr : IsReflectionPositiveState ν.toMeasure) (hP : P.Fits) (I : Input β i j ν C P)
    (hm : ∀ v, MeasurePreserving (Model.move v) ν.toMeasure ν.toMeasure) (x z : ι → Site)
    (U : Finset ι) : ((scene P i j ν hm x z ∅ (fun _ => 0)).view U).Good :=
  tower_good hr hP I hm (shifted x z U) (E := ∅) (Z := fun _ => 0) (Tame.const 0)
    (by simp) measurable_const

theorem pick_start (U : Finset ι) : (scene P i j ν hm x z E Z).pick U (startDress i j x) =
    startDress i j (shifted x z U) := by
  unfold Choice.pick scene startDress
  congr 1
  funext u k
  by_cases hk : k ∈ U <;> simp [shifted,hk]

theorem scene_join (I : Input β i j ν C P) (hP : P.Fits) (hs : IsSpinSymmetric ν)
    {k : ι} {l d : ℕ} (hl : 1 ≤ l) (hl' : l ≤ P.J) (hd : 1 ≤ d) (hds : d ≤ P.M ^ l)
    (hv : ∀ c, Even (z k c) ∧ |z k c| ≤ (d:ℤ)) :
    (scene P i j ν hm x z E Z).CanJoin l k (fee P.K (P.M^l) d) := by
  intro U hU
  have hp : shifted x z U k = x k := ite_eq_right hU
  have he : (scene P i j ν hm x z E Z).combine l k = joined i j P l (x k) (z k) :=
    funext fun σ => (joined_eq _ σ).symm
  rw [he]
  change ((scene P i j ν hm x z E Z).view U).Entry l 0 0 l (shifted x z U k) _ _ _ _
  rw [hp]
  have h := joined_entry I hP hs hm (shifted x z U) ∅ Z hl hl' hd hds hv (x k)
  exact ⟨h.time,h.pos,h.lip,h.mean,h.filter,h.moment,h.count,h.home,h.home'⟩

variable [Fintype ι] {D : Finset (Finset (Option ι))}

theorem scene_start (I : Input β i j ν C P) (hP : P.Fits) (hs : IsSpinSymmetric ν)
    (h₀ : ∀ y, link ν.toMeasure (amp i j y) (amp i j y) ≤ C * P.size 0 ^ 2)
    (hD : Family D) (hc : ∀ k, ∃ B ∈ D, some k ∈ B) (hl : ∑ B ∈ D, #B ≤ P.d)
    (τ : ι → ℕ) (a : ι → ℝ) :
    (scene P i j ν hm x z E Z).Ready (pending τ 0) (budget τ a (P.Λ ^ Fintype.card ι) 0)
      0 0 0 (initial D) (startDress i j x) := by
  rw [budget_zero]
  refine ⟨fun U _ => ?_, fun _ _ => ⟨rfl,rfl,rfl⟩⟩
  rw [pick_start]
  have v := start_valid I hP hs h₀ hm (shifted x z U) ∅ Z hD hc hl
  exact ⟨v.family, fun k => by
    have h := v.entry k
    exact ⟨h.time,h.pos,h.lip,h.mean,h.filter,h.moment,h.count,h.home,h.home'⟩,
    v.total,v.budget,fun _ h => absurd h (notMem_empty _),v.same,v.coef⟩

/-- The unscaled product of the initial cumulants. -/
def sample (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (Z : SpinConfiguration N → ℝ)
    (D : Finset (Finset (Option ι))) (x : ι → Site) : ℝ :=
  ∏ B ∈ D, cum ν.toMeasure (fun k => k.elim Z fun k => amp i j (x k)) B

omit [Fintype ι] in
theorem total_start (H : Finset ι) :
    (scene P i j ν hm x z E Z).total H (initial D) (startDress i j x) =
      alt H fun U => sample i j ν Z D (shifted x z U) := by
  refine alt_congr fun U _ => ?_
  rw [pick_start]
  simp only [value, Fintype.sum_unique, startDress, one_mul]
  refine prod_congr rfl fun B _ => congrArg (fun G => cum ν.toMeasure G B) (funext fun k => ?_)
  cases k with
  | none => rfl
  | some k => exact avg_single _ _

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine
end
