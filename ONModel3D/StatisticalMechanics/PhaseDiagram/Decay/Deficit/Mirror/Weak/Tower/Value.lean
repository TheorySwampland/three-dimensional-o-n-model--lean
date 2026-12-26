module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak.Tower.Weight

/-! Combine the terminal reading and errors from the two regimes of the same merge. -/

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

theorem value_le (hp : P.Fits) (hj : (P.M:ℝ)^P.J ≤ P.L)
    (hs : (mixed P W J a b ν hm x A).Good) (hd : Family D)
    (hv : (mixed P W J a b ν hm x A).Valid ∅ (fun _ j => amp a b (x j))
      (P.Λ^Fintype.card ι) 0 0 0 (initial D) (startDress a b x))
    (hc : ∀ t s, Reach (switched P W J x A) 0 P.J (initial D) t s →
      cost P.M P.L P.ρ P.ε P.J t s ≤ Z) :
    |value ν.toMeasure Model.move (fun _ => 0) (fun _ : Unit => 1) D (startDress a b x)| ≤
      branch (initial D) * (scale P (Fintype.card ι) Z * width P (Fintype.card ι) P.J +
        scale P (Fintype.card ι) Z * errors P (Fintype.card ι)) := by
  let S := mixed P W J a b ν hm x A
  let m := Fintype.card ι
  let u := fun _ : Unit => (1:ℝ)
  have ha : 0 ≤ P.Λ^m := pow_nonneg (zero_le_one.trans hp.one) _
  have hw (t s) (hr : Reach S.frame 0 S.last (initial D) t s) :
      S.weight s ≤ weightCap P m Z t := weight hp hj hd hr (hc _ _ hr)
  have he : ∑ t ∈ Ico 0 S.last, 2 * S.label * S.error u (P.Λ^m) (t+1) (weightCap P m Z t) =
      scale P m Z * errors P m := by
    rw [errors,mul_sum]
    refine sum_congr rfl fun t _ => ?_
    have hf : S.drift (t+1) = Model.fault P (t+1) := rfl
    have hq : S.unit = ((P.d:ℝ)^2 * (2 * P.d : ℕ)) := rfl
    rw [Tower.error,hf,hq,show S.label = P.d from rfl,Merge.price_eq]
    simp only [Fintype.sum_unique,u,abs_one,one_mul]
    ring
  change _ ≤ branch _ * (scale P m Z * width P m P.J + scale P m Z * errors P m)
  rw [← he]
  refine Tower.merge_bound hs ha (Nat.zero_le _) hv
    (fun _ _ _ i j _ _ _ => ⟨notMem_empty i,notMem_empty j⟩) hw (a := u) ?_
  intro s d hr hvalid
  have hq : 0 ≤ S.unit ^ S.label := pow_nonneg (zero_le_one.trans hs.unit_one) _
  have h := hvalid.abs_value_le hs u
  simp only [Fintype.sum_unique,u,abs_one,one_mul] at h
  rw [← Merge.price_eq]
  exact h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hw _ _ hr) ha) hq)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak
end
