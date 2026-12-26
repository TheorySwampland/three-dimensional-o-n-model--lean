module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Dual
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Past.Pair

/-! A separated smoothing error in a product, squared after conditioning on
the real plane and the past. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Past

open Finset MeasureTheory Cumulant
open Cumulant.Model (sites Param IsFace Apart kernel)
open Mirror.Merge (radius Reads Levels)
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)

variable {ι : Type} [DecidableEq ι] {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {x : ι → Site} {p : ℤ} {P : Param} {l r k q : ℕ} {i : ι} {D : Finset ι}

open Mirror.Merge (padded probe probeCap mass)

variable {X : ι → SpinConfiguration N → ℝ} {B : ι → ℝ} {A β : ℝ}
  {F : SpinConfiguration N → ℝ} {θ : Site →₀ ℝ} {C : Finset (Option ι)}

omit [DecidableEq ι] in
theorem prod_tame (h : Reads D x r X B) : Tame fun σ => ∏ i ∈ D, X i σ :=
  ⟨h.measurable Subset.rfl,_,h.abs_le Subset.rfl⟩

theorem probe_expand (hi : i ∉ D)
    (h : Reads D x (radius P l) X B)
    (hf : Measurable[sites (ball (x i) (radius P l))] F) (ha : ∀ σ, |F σ| ≤ A)
    (hP : P.Fits) (hr : 1 ≤ r) (hrl : r ≤ l) :
    Reads (insert i D) x (radius (enlarge P) l) (probe i (kernel P.K P.M r) F X)
      (probeCap i P.K A B) := by
  have hv := Mirror.Merge.probe_reads hi (Model.kernel_spec hP.K hP.order hr) hf ha h
  exact ⟨fun j hj => (hv.field _ hj).mono
    (Model.sites_mono (ball_mono _ (radius_enlarge hP hrl))) le_rfl,hv.bound⟩

variable [Fintype ι]

/-- Space and mass sufficient for the reflected reading at every available layer. -/
structure Room (P : Param) (ι : Type) [Fintype ι] : Prop where
  plus : 24*(P.d+1) ≤ P.M
  levels : Levels P.M P.L P.J
  order : P.ε ≤ 1/4
  labels : 2*Fintype.card ι ≤ P.d
  budget : (1 + 4 * (P.K:ℝ))^3 * Mirror.Merge.mass P.K ≤ 1 + P.Λ

theorem square (h : Threshold.BoundaryState β ν) (hp : P.Fits) (ht : Room P ι)
    (hx : Zone P.M P.L p x) (hr : 1 ≤ r) (hrl : r ≤ l) (hj : l ≤ P.J)
    (hi : i ∉ D) (hd : ∀ j ∈ D, some j ∈ C) (hf : Apart x ∅ (P.gap l) C i)
    (hF : Measurable[sites (ball (x i) (radius P l))] F) (hA : ∀ σ, |F σ| ≤ A)
    (hG : Reads D x (radius P l) X B) :
    let T := fun σ => ∏ j ∈ insert i D, probe i (kernel P.K P.M r) F X j σ
    (∫ σ, condExp (past N p) ν.toMeasure T σ ^ 2 ∂ν.toMeasure) ≤
      P.gain l * Mirror.Merge.mass P.K * (A * ∏ j ∈ D, B j)^2 := by
  intro T
  have hs := fits_enlarge hp ht.plus
  have hv := probe_expand hi hG hF hA hp hr hrl
  have h₁ := prod_tame hv
  rw [← Mirror.Small.pairing_of_memLp h h₁.1 (tame_lp h₁ ν.toMeasure 2)
    (hv.depends Subset.rfl (fun j _ => hx.ball hs ht.order ht.levels
      (mem_Icc.mpr ⟨hr.trans hrl,hj⟩) j))]
  have hg := Mirror.Merge.Region.groups (P := enlarge P) hx.region hs ht.order ht.levels
  have hm : Fintype.card (ι ⊕ ι) ≤ (enlarge P).d := by
    rw [Fintype.card_sum]; unfold enlarge; have := ht.labels; dsimp; omega
  have hb := Mirror.Merge.separate hg (Current.signed h).1 hs ht.budget hm hr hrl hj
    (mem_insert_self _ _) (free_inside hf hd) (T := others i D)
    (subset_of_eq (erase_insert (not_left hi)).symm) (hF.mono
      (Model.sites_mono (ball_mono _ (Nat.le_trans (Nat.le_add_right _ _) (radius_enlarge hp hrl))))
      le_rfl) hA (across_reads hG hv
        ((Nat.le_add_right _ _).trans (radius_enlarge hp hrl)) p)
  rw [side_prod,Mirror.Merge.probe_cap_eq hi] at hb
  refine le_trans (le_of_eq ?_) ((le_abs_self _).trans (hb.trans_eq ?_))
  · refine integral_congr_ae (.of_forall fun σ => ?_)
    dsimp only [T]
    rw [across_prod,probed hi,mul_assoc]
    rfl
  change P.gain l * _ = _
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Past
end
