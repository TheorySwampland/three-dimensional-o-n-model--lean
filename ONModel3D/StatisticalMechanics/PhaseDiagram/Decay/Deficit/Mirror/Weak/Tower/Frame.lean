module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak.Scale.Cost

/-! Changing the test for renewal leaves the smoothing operators and initial readings unchanged. -/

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

def mixed (P : Param) (W : ℝ) (J : ℕ) (a b : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N))
    (hm : ∀ z, MeasurePreserving (Model.move z) ν.toMeasure ν.toMeasure)
    (x : ι → Site) (A : Finset ι) : Tower ι (SpinConfiguration N) ν.toMeasure :=
  { Model.tower P a b ν hm x ∅ (fun _ => 0) with frame := switched P W J x A }

theorem Range.good (h : Range P W X J) (hg : Merge.Groups (first P J W) x (Price.sides A))
    (hr : IsReflectionPositiveState ν.toMeasure) (hp : P.Fits) (I : Input β a b ν C P)
    (hd : Fintype.card ι ≤ P.d) (hb : (1 + 4 * (P.K:ℝ))^3 * Merge.mass P.K ≤ 1 + P.Λ) :
    (mixed P W J a b ν hm x A).Good := by
  have hs := Model.tower_good hr hp I hm x (E := ∅) (Z := fun _ => 0)
    (.const 0) (by simp) measurable_const
  refine ⟨hs.extra_tame,hs.extra_square,hs.extra_le,hs.extra_field,hs.label,hs.norm,
    hs.near,hs.radius,hs.kernel,hs.bound,hs.size_pos,hs.size_anti,hs.moment,hs.cut,
    hs.deep,hs.gain_pos,hs.gain_le,?_⟩
  intro l r hr₁ hrl hj S i hi hf T ht F B hF hB G H hG
  change (switched P W J x A).free l S i at hf
  simp only [switched] at hf
  split at hf
  · rename_i hl
    have h' : 0 ≤ B := (abs_nonneg _).trans (hB ν.toMeasure.nonempty_of_neZero.some)
    have he : 0 ≤ B * ∏ j ∈ T, H j := mul_nonneg h' (prod_nonneg fun j hj => (hG j hj).2.1)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (h.gain_le hp (mem_Icc.mpr
      ⟨hr₁.trans hrl,hl⟩)) he)
    refine Merge.separate (P := first P J W) (G := G) (H := H) (F := F) (A := B)
      (ν := ν) (l := l) (C := S) (i := i) (r := r) hg hr (first_fits hp h.width J) hb hd hr₁ hrl hl hi hf ht hF hB
      ⟨?_,fun j hj => (hG j hj).2.2⟩
    intro j hj
    cases j with
    | none => exact absurd (mem_erase.mp (ht hj)).2 (show none ∉ S from hf.1)
    | some j => exact (hG _ hj).1
  · exact hs.separate l r hr₁ hrl hj S i hi hf T ht F B hF hB G H hG

theorem start (I : Input β a b ν C P) (hp : P.Fits) (hs : IsSpinSymmetric ν)
    (h₀ : ∀ v, link ν.toMeasure (amp a b v) (amp a b v) ≤ C * P.size 0 ^ 2)
    (hD : Family D) (hc : ∀ j, ∃ B ∈ D, some j ∈ B) (hl : ∑ B ∈ D, #B ≤ P.d) :
    (mixed P W J a b ν hm x A).Valid ∅ (fun _ j => amp a b (x j)) (P.Λ ^ Fintype.card ι)
      0 0 0 (initial D) (startDress a b x) := by
  have h := Model.start_valid I hp hs h₀ hm x ∅ (fun _ => 0) hD hc hl
  refine ⟨h.family,fun i => ?_,h.total,h.budget,h.keep,h.same,h.coef⟩
  have e := h.entry i
  exact ⟨e.time,e.pos,e.lip,e.mean,e.filter,e.moment,e.count,e.home,e.home'⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Weak
end
