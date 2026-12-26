module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Signed.Track

/-! The signed estimate at a fixed terminal level. Its numerical price uses the ordinary merge cost at the auxiliary positions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Signed

open Finset

open MeasureTheory

open Cumulant (initial Reach Near State cost Family Dress value branch)
open Cumulant.Model (Param Input)
open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)
open QuantumFieldTheory.SpinField.Critical (IsSpinSymmetric)

variable {ι 𝒰 : Type} [Fintype ι] [DecidableEq ι] {P : Param} {T : Track ι 𝒰}
  {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {hm : ∀ z, MeasurePreserving (Cumulant.Model.move z) ν.toMeasure ν.toMeasure}
  {D : Finset (Finset (Option ι))} {β C : ℝ}

variable [Fintype 𝒰] {Z X : ℝ}

/-- The initial weighted sum of products of unscaled cumulants. -/
def Track.initial (T : Track ι 𝒰) (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N))
    (D : Finset (Finset (Option ι))) : ℝ :=
  ∑ u, T.weight u * ∏ B ∈ D,
    Cumulant.cum ν.toMeasure (fun k => k.elim (fun _ => 0) fun k => amp i j (T.x u k)) B

theorem Track.Setup.total (h : T.Setup P) :
    (T.batch P i j ν hm).total (Cumulant.initial D) (Cumulant.Model.startDress i j (T.x T.origin)) =
      T.initial i j ν D := by
  refine sum_congr rfl fun u _ => congrArg (T.weight u * ·) ?_
  rw [Batch.term, T.initial_eq i j u (h.fixed u)]
  simp only [value, Cumulant.Model.startDress, Fintype.sum_unique, one_mul]
  refine prod_congr rfl fun B _ => congrArg (fun G => Cumulant.cum ν.toMeasure G B)
    (funext fun k => ?_)
  cases k with
  | none => rfl
  | some k => exact Cumulant.avg_single (Cumulant.Model.calculus i j ν hm) _

theorem Track.Setup.merge (h : T.Setup P)
    (hr : IsReflectionPositiveState ν.toMeasure) (hs : IsSpinSymmetric ν)
    (hP : P.Fits) (I : Input β i j ν C P)
    (h₀ : ∀ v, link ν.toMeasure (amp i j v) (amp i j v) ≤ C * P.size 0 ^ 2)
    (hJ : (P.M:ℝ)^P.J ≤ P.L) (hb : (1 + 4 * (P.K:ℝ))^3 * Merge.mass P.K ≤ 1 + P.Λ)
    (hd : Fintype.card ι ≤ P.d) (hD : Family D) (hn : ∀ B ∈ D, none ∉ B)
    (hc : ∀ a, ∃ B ∈ D, some a ∈ B) (hl : ∑ B ∈ D, #B ≤ P.d)
    (hW : ∀ t s, Reach (Cumulant.Model.frame P T.y ∅) 0 P.J (Cumulant.initial D) t s →
      cost P.M P.L P.ρ P.ε P.J t s ≤ Z)
    (hx : 0 ≤ X)
    (last : ∀ s d, Reach (Cumulant.Model.frame P T.y ∅) 0 P.J (Cumulant.initial D) P.J s →
      (T.batch P i j ν hm).Valid (P.Λ ^ Fintype.card ι) P.J 0 0 s d →
        |(T.batch P i j ν hm).total s d| ≤ X) :
    |T.initial i j ν D| ≤ branch (Cumulant.initial D) *
      (X + ((∑ u, |T.weight u|) * Merge.scale P (Fintype.card ι) Z) *
        Merge.errors P (Fintype.card ι)) := by
  let S := T.batch P i j ν hm
  let m := Fintype.card ι
  have hA : 0 ≤ P.Λ^m := pow_nonneg (zero_le_one.trans hP.one) _
  have hZ : 0 ≤ Z := (show 0 ≤ cost P.M P.L P.ρ P.ε P.J 0 (Cumulant.initial D) by
    have := hP.L
    unfold cost
    positivity).trans (hW 0 _ .start)
  have hw (t) : 0 ≤ Merge.weightCap P m Z t := by
    have := hP.β
    have := hP.L
    unfold Merge.weightCap Merge.width
    positivity
  have hv (t s) (he : Reach S.base.frame 0 S.base.last (Cumulant.initial D) t s) :
      S.base.weight s ≤ Merge.weightCap P m Z t :=
    Cumulant.Model.weight_le (i := i) (j := j) hP hJ hm T.y ∅ (fun _ => 0) hD he (hW t s he)
  have hp := (h.common hr hP I hd hb hn).telescope hA (h.start I hP hs h₀ hD hc hl) hx hw hv last
  rw [h.total] at hp
  refine hp.trans_eq (congrArg _ (congrArg _ ?_))
  rw [Merge.errors, mul_sum]
  refine sum_congr rfl fun t _ => ?_
  have he : S.base.drift (t+1) = Cumulant.Model.fault P (t+1) := rfl
  have hq : S.base.unit = ((P.d:ℝ)^2 * (2 * P.d : ℕ)) := rfl
  change 2 * (S.base.label:ℝ) * S.base.error T.weight (P.Λ^m) (t+1) (Merge.weightCap P m Z t) = _
  rw [Cumulant.Tower.error, he, hq, show S.base.label = P.d from rfl, Merge.price_eq]
  unfold m
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Signed
end
