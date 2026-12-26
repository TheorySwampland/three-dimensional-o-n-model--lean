module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Rate

/-! The signed merging estimate, slow/fine.md (7), before the count of positions.
The multiplicative constant depends on the number of labels and on the order of
smoothing. The dependence on the cell sizes is confined to the slot gains. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine

open Finset MeasureTheory Cumulant Cumulant.Model
open QuantumFieldTheory.SpinField.Critical (IsSpinSymmetric)

variable {ι : Type} [DecidableEq ι] {P : Param} {τ : ι → ℕ} {a g : ι → ℝ} {d : ι → ℕ}
  {β C c Z₀ : ℝ} {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}
  {x z : ι → Site} {E : Set Site} {Z : SpinConfiguration N → ℝ}
  {hm : ∀ v, MeasurePreserving (Model.move v) ν.toMeasure ν.toMeasure}

theorem reach_le {K : Frame ι} {J t : ℕ} {s₀ s : State ι} (h : Reach K 0 J s₀ t s) : t ≤ J := by
  cases h with
  | start => exact Nat.zero_le _
  | step _ ht _ => exact ht.le
  | next _ ht _ => exact ht

/-- Capacity immediately after joining a label. -/
def charge (P : Param) (τ d : ι → ℕ) (k : ι) : ℝ := fee P.K (P.M ^ τ k) (d k)

variable [Fintype ι] {D : Finset (Finset (Option ι))}

theorem sample_probe (I : Input β i j ν C P) (hP : P.Fits) {k : ℕ}
    (hQ : (rated P k).Fits) (hS : (rated P k).Small) (hs : IsSpinSymmetric ν)
    (h₀ : ∀ y, link ν.toMeasure (amp i j y) (amp i j y) ≤ C * P.size 0 ^ 2)
    (hρ : 1 ≤ P.ρ) (hJ : (P.M:ℝ) ^ P.J ≤ P.L) (hd : 26 * Fintype.card ι ≤ P.d)
    (hD : Family D) (hc : ∀ k, ∃ B ∈ D, some k ∈ B) (hl : ∑ B ∈ D, #B ≤ P.d)
    (hp : Price P τ (charge P τ d) g c)
    (hv : ∀ k, 0 < τ k → 1 ≤ d k ∧ d k ≤ P.M ^ τ k ∧ ∀ u, Even (z k u) ∧ |z k u| ≤ (d k:ℤ))
    (hclear : ∀ t, ∀ k ∈ pending τ t, Clear x z (P.gap (t+1)) k)
    {Y : SpinConfiguration N → ℝ}
    (hg : ∀ U, (((scene P i j ν hm x z E Y).relax (rated P k).gain).view U).Good)
    (hZ : ((scene P i j ν hm x z E Y).relax (rated P k).gain).Probes Z)
    (hw : ∀ t s, Reach (frame P x ∅) 0 P.J (initial D) t s → cost P.M P.L P.ρ P.ε P.J t s ≤ Z₀) :
    |alt (pending τ 0) (fun U => sample i j ν Z D (shifted x z U))| ≤
      2 * branch (initial D) * (((P.d:ℝ) ^ 2 * (2 * P.d : ℕ)) ^ P.d *
        (16 * P.M * P.Λ ^ 3 * P.β) ^ Fintype.card ι *
          ((2*c) ^ Fintype.card ι * (∏ i, g i) * Z₀) *
            (P.L / P.M ^ P.J) ^ (P.ρ * Fintype.card ι)) := by
  let W := (scene P i j ν hm x z E Y).relax (rated P k).gain
  let V := (2*c) ^ Fintype.card ι * (∏ i, g i) * Z₀
  have hV : 0 ≤ V := by
    have hZ : 0 ≤ Z₀ := le_trans (by have := hP.L; have := hP.M_pos; unfold cost; positivity)
      (hw 0 _ .start)
    have hprod := prod_nonneg (s := univ) fun k _ => hp.gain k
    have := hp.one
    unfold V
    positivity
  have hr : W.Run (initial D) (pending τ) (budget τ (charge P τ d) (P.Λ ^ Fintype.card ι))
      (charge P τ d) := by
    refine run (x := x) (z := z) hP hD hc rfl (fun U => rfl) rfl hg hp.time hclear
      (fun k _ => hp.nonneg k) (pow_nonneg (zero_le_one.trans hP.one) _) fun k hk => ?_
    obtain ⟨hd,hd',hvk⟩ := hv k hk
    exact (scene_join (E := E) (Z := Y) (x := x) (hm := hm) I hP hs hk (hp.time k) hd hd' hvk).relax_gain _
  have hs0 := scene_start (hm := hm) (x := x) (z := z) (E := E) (Z := Y)
    I hP hs h₀ hD hc hl τ (charge P τ d)
  have h := hr.bound_test hZ (hs0.relax_gain _) (allowance P (Fintype.card ι) V)
    (fun t _ => allowance_nonneg hP hV _ _) fun t s hr =>
      hp.weight (hm := hm) (i := i) (j := j) (E := E) (Z := Y) (z := z) hP hρ hJ hd hD hr (reach_le hr) (hw _ _ hr)
  have ha : W.assess Z (pending τ 0) (initial D) (startDress i j x) =
      alt (pending τ 0) (fun U => sample i j ν Z D (shifted x z U)) :=
    total_start (P := P) (hm := hm) (E := E) _
  rw [← ha]
  have hq : 0 < W.base.unit := one_pos.trans_le (hg ∅).unit_one
  refine h.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (allowance_sum hQ hS hJ hV (Fintype.card ι)) (pow_nonneg hq.le W.base.label))
      (Nat.cast_nonneg (branch (initial D)))).trans_eq ?_)
  change (branch (initial D):ℝ) * (((P.d:ℝ)^2 * (2 * P.d : ℕ))^P.d *
    (2 * ((16 * P.M * P.Λ ^ 3 * P.β) ^ Fintype.card ι * V *
      (P.L / P.M ^ P.J) ^ (P.ρ * Fintype.card ι)))) = _
  unfold V
  ring

theorem sample_le (I : Input β i j ν C P) (hP : P.Fits) (hS : P.Small) (hs : IsSpinSymmetric ν)
    (h₀ : ∀ y, link ν.toMeasure (amp i j y) (amp i j y) ≤ C * P.size 0 ^ 2)
    (hρ : 1 ≤ P.ρ) (hJ : (P.M:ℝ) ^ P.J ≤ P.L) (hd : 26 * Fintype.card ι ≤ P.d)
    (hD : Family D) (hc : ∀ k, ∃ B ∈ D, some k ∈ B) (hl : ∑ B ∈ D, #B ≤ P.d)
    (hp : Price P τ (charge P τ d) g c)
    (hv : ∀ k, 0 < τ k → 1 ≤ d k ∧ d k ≤ P.M ^ τ k ∧ ∀ u, Even (z k u) ∧ |z k u| ≤ (d k:ℤ))
    (hclear : ∀ t, ∀ k ∈ pending τ t, Clear x z (P.gap (t+1)) k)
    (hg : ∀ U, ((scene P i j ν hm x z E Z).view U).Good)
    (hw : ∀ t s, Reach (frame P x ∅) 0 P.J (initial D) t s → cost P.M P.L P.ρ P.ε P.J t s ≤ Z₀) :
    |alt (pending τ 0) (fun U => sample i j ν Z D (shifted x z U))| ≤
      2 * branch (initial D) * (((P.d:ℝ) ^ 2 * (2 * P.d : ℕ)) ^ P.d *
        (16 * P.M * P.Λ ^ 3 * P.β) ^ Fintype.card ι *
          ((2*c) ^ Fintype.card ι * (∏ i, g i) * Z₀) *
            (P.L / P.M ^ P.J) ^ (P.ρ * Fintype.card ι)) :=
  sample_probe (hm := hm) (E := E) (Y := Z) (k := P.K) I hP hP hS hs h₀ hρ hJ hd hD hc hl hp hv hclear
    hg (Choice.own (W := scene P i j ν hm x z E Z) hg) hw

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine
end
