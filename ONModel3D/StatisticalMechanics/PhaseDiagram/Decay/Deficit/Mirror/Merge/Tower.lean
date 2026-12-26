module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Merge.Transfer

/-! The grouped tower at physical positions. Only the criterion for a free label is changed.
The smoothing kernels, moment bounds and price of a step are the ordinary ones. -/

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

open Cumulant (Tower Family initial State cost Reach)
open Cumulant.Model (Param Input startDress)
open QuantumFieldTheory.SpinField.Critical (IsSpinSymmetric)

variable [Fintype ι] {P : Param} {L : ι → List (Finset ι)}
  {a b : Fin N} {β C : ℝ} {D : Finset (Finset (Option ι))} {y : ι → Site}

/-- The same underlying model and moment estimates with the grouped frame. -/
def grouped (P : Param) (a b : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N))
    (hm : ∀ z, MeasurePreserving (Cumulant.Model.move z) ν.toMeasure ν.toMeasure)
    (x : ι → Site) (L : ι → List (Finset ι)) : Tower ι (SpinConfiguration N) ν.toMeasure :=
  { Cumulant.Model.tower P a b ν hm x ∅ (fun _ => 0) with frame := frame P x L }

variable {hm : ∀ z, MeasurePreserving (Cumulant.Model.move z) ν.toMeasure ν.toMeasure}

theorem Groups.good (h : Groups P x L) (hr : IsReflectionPositiveState ν.toMeasure)
    (hP : P.Fits) (I : Input β a b ν C P) (hd : Fintype.card ι ≤ P.d)
    (hb : (1 + 4 * (P.K:ℝ))^3 * mass P.K ≤ 1 + P.Λ) :
    (grouped P a b ν hm x L).Good := by
  have hs := Cumulant.Model.tower_good hr hP I hm x (E := ∅) (Z := fun _ => 0)
    (.const 0) (by simp) measurable_const
  refine ⟨hs.extra_tame, hs.extra_square, hs.extra_le, hs.extra_field, hs.label, hs.norm,
    hs.near, hs.radius, hs.kernel, hs.bound, hs.size_pos, hs.size_anti, hs.moment, hs.cut,
    hs.deep, hs.gain_pos, hs.gain_le, ?_⟩
  intro l r hr₁ hrl hj S i hi hf T ht F A hF hA G H hG
  refine separate h hr hP hb hd hr₁ hrl hj hi hf ht hF hA ⟨?_,fun j hj => (hG j hj).2.2⟩
  intro j hj
  cases j with
  | none => exact absurd (mem_erase.1 (ht hj)).2 (show none ∉ S from hf.1)
  | some j => exact (hG _ hj).1

/-- The initial point readings are valid in the grouped frame. -/
theorem start (I : Input β a b ν C P) (hP : P.Fits) (hs : IsSpinSymmetric ν)
    (h₀ : ∀ v, link ν.toMeasure (amp a b v) (amp a b v) ≤ C * P.size 0 ^ 2)
    (hD : Family D) (hc : ∀ j, ∃ B ∈ D, some j ∈ B) (hl : ∑ B ∈ D, #B ≤ P.d) :
    (grouped P a b ν hm x L).Valid ∅ (fun _ j => amp a b (x j)) (P.Λ ^ Fintype.card ι)
      0 0 0 (initial D) (startDress a b x) := by
  have h := Cumulant.Model.start_valid I hP hs h₀ hm x ∅ (fun _ => 0) hD hc hl
  refine ⟨h.family,fun i => ?_,h.total,h.budget,h.keep,h.same,h.coef⟩
  have e := h.entry i
  exact ⟨e.time,e.pos,e.lip,e.mean,e.filter,e.moment,e.count,e.home,e.home'⟩

/-- The ordinary weight estimate can be invoked at the auxiliary positions. -/
theorem Aligned.weight (hy : Aligned P x y L) (hP : P.Fits) (hJ : (P.M:ℝ) ^ P.J ≤ P.L)
    (hD : Family D) (hn : ∀ B ∈ D, none ∉ B)
    {t : ℕ} {s : State ι} (hr : Reach (frame P x L) 0 P.J (initial D) t s) {Z₀ : ℝ}
    (hz : cost P.M P.L P.ρ P.ε P.J t s ≤ Z₀) :
    (grouped P a b ν hm x L).weight s ≤
      (16 * P.M * P.Λ ^ 2 * P.β) ^ Fintype.card ι * (P.L / P.M ^ t) ^ (P.ρ * Fintype.card ι) * Z₀ :=
  Cumulant.Model.weight_le (i := a) (j := b) hP hJ hm y ∅ (fun _ => 0) hD (hy.history hn hr) hz

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Merge
end
