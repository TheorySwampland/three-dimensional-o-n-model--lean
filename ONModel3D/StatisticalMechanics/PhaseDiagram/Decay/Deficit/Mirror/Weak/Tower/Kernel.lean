module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak.Tower.Value

/-! The mixed tower with its full set of endpoints yields the amplitude cumulant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak

open Finset MeasureTheory Cumulant
open Cumulant.Model (Param IsFace)
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)
open Merge (Levels)

variable {ι : Type} [DecidableEq ι] {x y : ι → Site} {A : Finset ι} {P : Param}
  {J t l : ℕ} {W X : ℝ} {s s' : State ι} {D : Finset (Finset (Option ι))}

open Cumulant.Model (Input startDress)
open QuantumFieldTheory.SpinField.Critical (IsSpinSymmetric)
open Merge (scale width errors weightCap)

variable [Fintype ι] {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {a b : Fin N} {β C Z : ℝ}
  {hm : ∀ z, MeasurePreserving (Model.move z) ν.toMeasure ν.toMeasure}

omit [DecidableEq ι] in
theorem whole_size : ∑ C ∈ whole ι, #C = Fintype.card ι := by simp [whole]

theorem Range.kernel (h : Range P W X J) (hg : Merge.Groups (first P J W) x (Price.sides A))
    (hr : IsReflectionPositiveState ν.toMeasure) (hs : IsSpinSymmetric ν)
    (hp : P.Fits) (hsmall : P.Small) (I : Input β a b ν C P)
    (h₀ : ∀ v, link ν.toMeasure (amp a b v) (amp a b v) ≤ C * P.size 0 ^ 2)
    (hb : (1 + 4 * (P.K:ℝ))^3 * Merge.mass P.K ≤ 1 + P.Λ)
    (hm₂ : 2 ≤ Fintype.card ι) (hd : Fintype.card ι ≤ P.d) (hz : 0 ≤ Z)
    (hc : ∀ t s, Reach (switched P W J x A) 0 P.J (initial (whole ι)) t s →
      cost P.M P.L P.ρ P.ε P.J t s ≤ Z) :
    |Count.kernel a b ν x| ≤ 2 * branch (initial (whole ι)) *
        (Merge.scale P (Fintype.card ι) Z * Merge.width P (Fintype.card ι) P.J) := by
  have hm : ∀ z, MeasurePreserving (Model.move z) ν.toMeasure ν.toMeasure :=
    fun z => Ratio.Trace.Shift.stationary hr z
  have hS := h.good (hm := hm) hg hr hp I hd hb
  have hv := start (hm := hm) (x := x) (A := A) (W := W) (J := J)
    I hp hs h₀ (whole_family hm₂) whole_cover (whole_size.le.trans hd)
  have hh := value_le hp h.large.low hS (whole_family hm₂) hv hc
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have he : value ν.toMeasure Model.move (fun _ => 0) (fun _ : Unit => (1:ℝ))
      (whole ι) (startDress a b x) = Count.kernel a b ν x := by
    rw [Count.kernel_eq]
    simp only [value,Fintype.sum_unique,startDress,one_mul]
    refine prod_congr rfl fun B _ => congrArg (fun G => cum ν.toMeasure G B) (funext fun k => ?_)
    cases k with
    | none => rfl
    | some k => exact avg_single (Model.calculus a b ν hm) _
  rw [he] at hh
  have herr : errors P (Fintype.card ι) ≤ Merge.width P (Fintype.card ι) P.J :=
    (Model.fault_sum hp hsmall h.large.low hd).trans (Real.one_le_rpow
      ((one_le_div (by have := hp.M_pos; positivity)).mpr h.large.low)
      (mul_nonneg hp.ρ (Nat.cast_nonneg _)))
  have h₁ : 0 ≤ Merge.scale P (Fintype.card ι) Z := by
    have := hp.β
    have := hp.one
    unfold Merge.scale
    positivity
  exact hh.trans ((mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left herr h₁)) (Nat.cast_nonneg _)).trans_eq (by ring))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak
end
