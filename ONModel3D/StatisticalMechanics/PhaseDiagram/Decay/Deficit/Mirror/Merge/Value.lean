module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Merge.Tower

/-! A signed sum on the grouped tower. The terminal term is kept separate from the errors
made during the merge, as required for the isolated labels in deficit-mirror.md, L9. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Merge

open Finset
open MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)
open Cumulant (ball)
open Cumulant.Model (sites IsFace ht_ball)

variable {ι : Type} [DecidableEq ι] {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {x : ι → Site} {X : ι → SpinConfiguration N → ℝ} {B : ι → ℝ}
  {D U : Finset ι} {i : ι} {r g v K : ℕ} {n : Normal}

open Cumulant (Tower Family initial State cost Reach Dress Close value branch)
open Cumulant.Model (Param Input startDress fault)
open QuantumFieldTheory.SpinField.Critical (IsSpinSymmetric)

variable [Fintype ι] {P : Param} {L : ι → List (Finset ι)}
  {a b : Fin N} {β C : ℝ} {D : Finset (Finset (Option ι))} {y : ι → Site}
  {hm : ∀ z, MeasurePreserving (Cumulant.Model.move z) ν.toMeasure ν.toMeasure} {Z₀ : ℝ}

/-- The scale-dependent part of the cost. -/
def width (P : Param) (m t : ℕ) := (P.L / P.M^t) ^ (P.ρ * m)

/-- The common coefficient in the terminal contribution and all errors. -/
def scale (P : Param) (m : ℕ) (Z₀ : ℝ) :=
  (((P.d:ℝ)^2 * (2 * P.d : ℕ)) ^ P.d) * (16 * P.M * P.Λ^3 * P.β)^m * Z₀

/-- The layer errors, before summing their powers of the scale ratios. -/
def errors (P : Param) (m : ℕ) :=
  ∑ t ∈ Ico 0 P.J, 2 * P.d * (fault P (t+1) * width P m t)

/-- The bound on `Tower.weight` at the end of level `t`. -/
def weightCap (P : Param) (m : ℕ) (Z₀ : ℝ) (t : ℕ) : ℝ :=
  (16 * P.M * P.Λ^2 * P.β)^m * width P m t * Z₀

theorem price_eq (P : Param) (m : ℕ) (Z₀ : ℝ) (t : ℕ) :
    (((P.d:ℝ)^2 * (2 * P.d : ℕ)) ^ P.d) * (P.Λ^m * weightCap P m Z₀ t) =
      scale P m Z₀ * width P m t := by
  have he : 16 * (P.M:ℝ) * P.Λ^3 * P.β = P.Λ * (16 * P.M * P.Λ^2 * P.β) := by ring
  rw [weightCap, scale, he, mul_pow P.Λ]
  ring

theorem signed_merge {𝒰 : Type} [Fintype 𝒰] {H : Finset ι} {d₀ : Dress ι (SpinConfiguration N) 𝒰}
    {X₀ : 𝒰 → ι → SpinConfiguration N → ℝ} {T : ℝ}
    (hy : Aligned P x y L) (hP : P.Fits) (hJ : (P.M:ℝ)^P.J ≤ P.L)
    (hS : (grouped P a b ν hm x L).Good) (hD : Family D) (hn : ∀ B ∈ D, none ∉ B)
    (hW : ∀ t s, Reach (Cumulant.Model.frame P y ∅) 0 P.J (initial D) t s →
      cost P.M P.L P.ρ P.ε P.J t s ≤ Z₀)
    (u : 𝒰 → ℝ)
    (h₀ : (grouped P a b ν hm x L).Valid H X₀ (P.Λ^Fintype.card ι) 0 0 0 (initial D) d₀)
    (hH : ∀ t s B i j, Reach (frame P x L) 0 P.J (initial D) t s → t < P.J →
      Close (frame P x L) (t+1) s B i j → i ∉ H ∧ j ∉ H)
    (hT : ∀ s d, Reach (frame P x L) 0 P.J (initial D) P.J s →
      (grouped P a b ν hm x L).Valid H X₀ (P.Λ^Fintype.card ι) P.J 0 0 s d →
      |value ν.toMeasure Cumulant.Model.move (fun _ => 0) u s.blocks d| ≤ T) :
    |value ν.toMeasure Cumulant.Model.move (fun _ => 0) u D d₀| ≤ branch (initial D) *
      (T + ((∑ i, |u i|) * scale P (Fintype.card ι) Z₀) * errors P (Fintype.card ι)) := by
  let S := grouped P a b ν hm x L
  let m := Fintype.card ι
  have hA : 0 ≤ P.Λ^m := pow_nonneg (zero_le_one.trans hP.one) _
  have hw (t s) (hr : Reach S.frame 0 S.last (initial D) t s) :
      S.weight s ≤ weightCap P m Z₀ t :=
    hy.weight hP hJ hD hn hr (hW _ _ (hy.history hn hr))
  have h := Tower.merge_bound hS hA (Nat.zero_le _) h₀ hH hw (a := u) hT
  refine h.trans_eq (congrArg _ (congrArg _ ?_))
  rw [errors, mul_sum]
  refine sum_congr rfl fun t _ => ?_
  have he : S.drift (t+1) = fault P (t+1) := rfl
  have hq : S.unit = ((P.d:ℝ)^2 * (2 * P.d : ℕ)) := rfl
  change 2 * (S.label:ℝ) * S.error u (P.Λ^m) (t+1) (weightCap P m Z₀ t) = _
  rw [Tower.error, he, hq, show S.label = P.d from rfl, price_eq]
  unfold m
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Merge
end
