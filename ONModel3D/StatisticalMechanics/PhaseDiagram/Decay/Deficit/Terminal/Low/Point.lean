module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Low.Cauchy
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Low.Gram

/-! Pointwise low-table bounds valid for any weight in the unit interval. All of the
random cost is contained in the same posterior moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal

open Finset MeasureTheory Table.Partition Report Deficit.Subspace

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}
  {R r K n b l : ℕ} {A s w C u : ℝ} {p t : ℤ} {J : Type} [Fintype J] [DecidableEq J]
  {X : J → Finset Site} {D : Finset Site} {P : Protocol ↥D K}
  {G ζ : Record K → SpinConfiguration N → ℝ} {ξ : Record K}

theorem continuous_appell (x : J → Site) :
    Continuous (Tensor.appell (state ν.toMeasure) (signalAt i j ν R) x) := by
  let e := (Fintype.equivFin J).symm
  rw [← funext (appell_equiv _ _ e x)]
  exact Mirror.appell_continuous _

omit [DecidableEq J] in
theorem tame_restrict {Z : (J → Site) → SpinConfiguration N → ℝ}
    (h : ∀ x, Tame (Z x)) (x : J → ↥D) : Tame (restrict D X Z x) := by
  unfold restrict clip
  split_ifs
  · exact h _
  · exact Screen.tame_const _

theorem passing_zero (hq : Regular (signal i j D) ν.toMeasure) :
    passing P (signal i j D) ν.toMeasure l ξ G (fun _ => 0) = 0 := by
  simp only [passing,mul_zero,P.cond_const hq]

theorem after_linear (h : Setting β ν i j) (hY : 1 ≤ unit i j ν R) :
    LinearOn (after P (signal i j D) ν.toMeasure l ξ) (signalAt i j ν R) :=
  linearOn_cond ((Screen.signal_bounded h D).regular _)
    (fun x => (Mirror.signal_continuous _ _ _ _ x).aestronglyMeasurable)
    (signal_one h hY) _ _

theorem passing_linear (h : Setting β ν i j) (hY : 1 ≤ unit i j ν R) (hG : Weight G) :
    LinearOn (passing P (signal i j D) ν.toMeasure l ξ G) (signalAt i j ν R) :=
  linearOn_weight ((Screen.signal_bounded h D).regular _)
    (fun x => (Mirror.signal_continuous _ _ _ _ x).aestronglyMeasurable)
    (signal_one h hY) (fun η => (hG.tame_test η).integrable) _ _

omit [DecidableEq J] in
theorem restrict_passing (hq : Regular (signal i j D) ν.toMeasure)
    (Z : (J → Site) → SpinConfiguration N → ℝ) :
    (fun x => passing P (signal i j D) ν.toMeasure l ξ G (restrict D X Z x)) =
      clip D X (fun x => passing P (signal i j D) ν.toMeasure l ξ G (Z x)) := by
  funext x
  unfold restrict clip
  split_ifs
  · rfl
  · exact passing_zero hq

theorem low_point {P : Protocol ↥(slab s w R) K}
    (h : Setting β ν i j) (hY : 1 ≤ unit i j ν R) (hh : Region s w A R r p)
    (hz : Prior i j ν A C R r) (hs : Screened P (signal i j _) (past N p) b ζ)
    (hl : l ≤ b) (hn : 1 ≤ n) (hG : Weight G) (h₃ : Fintype.card J ≤ 3)
    (hX : ∀ a, X a ⊆ ahead (slab s w R) A R r p)
    (hu : 1/R ≤ u) (hu' : u ≤ 1) (e : J) (hi : ∀ x ∈ X e, x 0 ∈ levels t u R) :
    rect X (fun x => passing P (signal i j _) ν.toMeasure l ξ G
      (Tensor.appell (state ν.toMeasure) (signalAt i j ν R) x)) ^ 2 ≤
      (r:ℝ)^(12*C+7)*budget P i j ν A R r n p l ξ*u^(1/4:ℝ) := by
  have hq := hs.signal.regular ν.toMeasure
  have hb : 1 ≤ budget P i j ν A R r n p l ξ := budget_one hq
  have hR := (by norm_num : 1 ≤ 16).trans hh.radius
  have hL := low_budget (r := r) (A := A) (ν := ν) (ξ := ξ) hs hl hn hR
  have h₁ := low_gram h hh hz hL (after_linear h hY) (P.cond_const hq _)
    (P.cond_const hq _) (by linarith) h₃ hX hu hu' e hi
  rw [← clip_size (D := slab s w R) (fun a => (hX a).trans (filter_subset _ _)),
    ← restrict_passing hq]
  refine (passing_gram hq hG (fun x => tame_restrict
    (fun _ => tame (continuous_bound (continuous_appell _))) x)).trans (h₁.trans ?_)
  have hu₀ := (by positivity : (0:ℝ) ≤ 1/R).trans hu
  rw [show 12*C+7 = 12*C+6+1 by ring,
    Real.rpow_add_one (zero_lt_one.trans_le hh.order').ne',← mul_assoc]
  have hr : (2:ℝ) ≤ r := by exact_mod_cast (by norm_num : 2 ≤ 216).trans hh.large
  gcongr

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal
end
