module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Touch.Fit

/-! A signed product bound for a family of isolated single or paired insertions, including the case with no smoothing level. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Touch

open Finset

open MeasureTheory
open Mirror.Insert (Rule)
open Sheet (Motion Window Incidence)
open Signed (Track)
open Cumulant (Family State Reach Dress)
open Cumulant.Model (move Param)
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)

variable {ι κ α : Type} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
  {R : Rule ι α} {M : Motion R} {hit : ι → Finset κ}
  {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}

variable [Fintype κ] {T : Track κ (Choice R)} {P : Param}
  {hm : ∀ z, MeasurePreserving (Cumulant.Model.move z) ν.toMeasure ν.toMeasure}
  {s : State κ} {d : Dress κ (SpinConfiguration N) Unit}
  {A τ : ℝ} {n : Normal}

variable [DecidableEq α] {L U : ι → ℤ} {r : ℕ} {D : Finset (Finset (Option κ))}

open QuantumFieldTheory.SpinField.Critical (IsSpinSymmetric)
open Cumulant (initial cost branch)
open Cumulant.Model (Input)
open Signed (terminal)
open Merge (scale errors)
open Finish (fee)
variable {β C Z b : ℝ} {k : ℕ}

theorem Space.bound [Zero α] (h : Space M hit T n L U r) (hlink : Link M hit T)
    (hw : ∀ u, T.weight u = ∏ l, R.weight l (u.val l)) (hr : radius P ≤ r)
    (hrp : IsReflectionPositiveState ν.toMeasure) (hn : Source.Steep ν n)
    (hs : T.Setup P) (hsig : IsSpinSymmetric ν) (hP : P.Fits) (I : Input β i j ν C P)
    (h₀ : ∀ v, link ν.toMeasure (amp i j v) (amp i j v) ≤ C * P.size 0 ^ 2)
    (hJ : (P.M:ℝ)^P.J ≤ P.L) (hb : (1 + 4 * (P.K:ℝ))^3 * Merge.mass P.K ≤ 1 + P.Λ)
    (hd : Fintype.card κ ≤ P.d) (hD : Family D) (hnone : ∀ B ∈ D, none ∉ B)
    (hc : ∀ a, ∃ B ∈ D, some a ∈ B) (hl : ∑ B ∈ D, #B ≤ P.d)
    (hW : ∀ t s, Reach (Cumulant.Model.frame P T.y ∅) 0 P.J (initial D) t s →
      cost P.M P.L P.ρ P.ε P.J t s ≤ Z)
    (hτ : (1 + (k:ℝ)) * (2 * P.d : ℕ) * 3 ≤ τ) (hwt : (∑ u, |T.weight u|) ≤ b) :
    |T.initial i j ν D| ≤ branch (initial D) *
      (fee (2*P.d) (Fintype.card κ) k τ b (Insert.price R univ) * terminal P (Fintype.card κ) Z +
        ((∑ u, |T.weight u|) * scale P (Fintype.card κ) Z) * errors P (Fintype.card κ)) := by
  have hmove : ∀ z, MeasurePreserving (Cumulant.Model.move z) ν.toMeasure ν.toMeasure :=
    fun z => Ratio.Trace.Shift.stationary hrp z
  have hg := (hs.common (hm := hmove) hrp hP I hd hb hnone).good
  have ht : 0 ≤ τ := le_trans (by positivity) hτ
  have hx := Insert.price_nonneg R univ
  by_cases hz : P.J = 0
  · let d := Cumulant.Model.startDress i j (T.x T.origin)
    have hv : (T.batch P i j ν hmove).Valid (P.Λ ^ Fintype.card κ) P.J 0 0 (initial D) d := by
      rw [hz]
      exact hs.start I hP hsig h₀ hD hc hl
    have he : Reach (Cumulant.Model.frame P T.y ∅) 0 P.J (initial D) P.J (initial D) := by
      rw [hz]
      exact .start
    have hclip := h.clipped hlink hw hr hrp hn hs hg hD hc hnone he hv (fun _ => rfl) ht
    have hfee := Finish.fee_nonneg (2*P.d) (Fintype.card κ) k ht
      (show 0 ≤ b from le_trans (sum_nonneg fun _ _ => abs_nonneg _) hwt) hx
    have ha := hv.terminal hg hnone (show 2 ≤ 2*P.d by have := hP.d; omega)
      (by omega) hτ hwt hx hclip
    have h₂ : errors P (Fintype.card κ) = 0 := by simp [errors,hz]
    rw [h₂, mul_zero, add_zero, ← hs.total (hm := hmove)]
    refine ha.trans (le_trans ?_ (le_mul_of_one_le_left ?_ (by exact_mod_cast Cumulant.branch_pos _)))
    · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (Cumulant.Model.weight_le (i := i) (j := j) hP hJ hmove T.y ∅
          (fun _ => 0) hD he (hW _ _ he)) (pow_nonneg (zero_le_one.trans hP.one) _)) hfee
    · have hz' : 0 ≤ Z := le_trans (by have := hP.L; unfold cost; positivity) (hW 0 _ .start)
      exact mul_nonneg hfee (Signed.terminal_nonneg hP _ hz')
  · exact hs.bound (hm := hmove) hrp hsig hP I h₀ hJ hb hd hD hnone hc hl hW hτ hwt hx
      (fun _ _ he hv => h.clipped hlink hw hr hrp hn hs hg hD hc hnone he hv
        (fun h' => (hz h').elim) ht)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Touch
end
