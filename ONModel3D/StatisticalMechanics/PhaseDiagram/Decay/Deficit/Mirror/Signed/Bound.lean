module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Signed.Merge
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Signed.Terminal

/-! The cost of signed averaging in terms of the clipped terminal bound and the spare label count. -/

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

open Merge (scale width errors weightCap)
open Finish (fee)
variable [Fintype 𝒰] {Z X b τ : ℝ} {k l : ℕ}

def terminal (P : Param) (m : ℕ) (Z : ℝ) :=
  P.Λ^m * weightCap P m Z P.J

theorem terminal_nonneg (hp : P.Fits) (m : ℕ) (hZ : 0 ≤ Z) : 0 ≤ terminal P m Z := by
  have := hp.L
  have := hp.β
  have := hp.one
  unfold terminal weightCap width
  positivity

theorem Track.Setup.bound (h : T.Setup P)
    (hr : IsReflectionPositiveState ν.toMeasure) (hs : IsSpinSymmetric ν)
    (hP : P.Fits) (I : Input β i j ν C P)
    (h₀ : ∀ v, link ν.toMeasure (amp i j v) (amp i j v) ≤ C * P.size 0 ^ 2)
    (hJ : (P.M:ℝ)^P.J ≤ P.L) (hb : (1 + 4 * (P.K:ℝ))^3 * Merge.mass P.K ≤ 1 + P.Λ)
    (hd : Fintype.card ι ≤ P.d) (hD : Family D) (hn : ∀ B ∈ D, none ∉ B)
    (hc : ∀ a, ∃ B ∈ D, some a ∈ B) (hl : ∑ B ∈ D, #B ≤ P.d)
    (hW : ∀ t s, Reach (Cumulant.Model.frame P T.y ∅) 0 P.J (Cumulant.initial D) t s →
      cost P.M P.L P.ρ P.ε P.J t s ≤ Z)
    (hτ : (1 + (k:ℝ)) * (2 * P.d : ℕ) * 3 ≤ τ) (hw : (∑ u, |T.weight u|) ≤ b)
    (hx : 0 ≤ X)
    (last : ∀ s d, Reach (Cumulant.Model.frame P T.y ∅) 0 P.J (Cumulant.initial D) P.J s →
      (T.batch P i j ν hm).Valid (P.Λ ^ Fintype.card ι) P.J 0 0 s d →
        (T.batch P i j ν hm).Clipped s d τ X) :
    |T.initial i j ν D| ≤ branch (Cumulant.initial D) *
      (fee (2*P.d) (Fintype.card ι) k τ b X * terminal P (Fintype.card ι) Z +
        ((∑ u, |T.weight u|) * scale P (Fintype.card ι) Z) * errors P (Fintype.card ι)) := by
  have hZ := (show 0 ≤ cost P.M P.L P.ρ P.ε P.J 0 (Cumulant.initial D) by
    have := hP.L
    unfold cost
    positivity).trans (hW 0 _ .start)
  have ht : 0 ≤ τ := le_trans (by positivity) hτ
  have hb' : 0 ≤ b := le_trans (sum_nonneg fun _ _ => abs_nonneg _) hw
  have hf := Finish.fee_nonneg (2*P.d) (Fintype.card ι) k ht hb' hx
  refine h.merge (hm := hm) hr hs hP I h₀ hJ hb hd hD hn hc hl hW
    (mul_nonneg hf (terminal_nonneg hP _ hZ)) ?_
  intro s d he V
  have hg := (h.common (hm := hm) hr hP I hd hb hn).good
  refine (V.terminal hg (Cumulant.Count.none_reach hn he)
    (show 2 ≤ 2 * P.d by have := hP.d; omega) (by omega) hτ hw hx (last _ _ he V)).trans ?_
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Cumulant.Model.weight_le (i := i) (j := j) hP hJ hm T.y ∅ (fun _ => 0) hD he (hW _ _ he))
      (pow_nonneg (zero_le_one.trans hP.one) _)) hf

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Signed
end
