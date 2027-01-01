module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Telescope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Region

/-! Expansion of a single active input, with the other branch filled by the normalized vacuum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full.Step

open Network Network.Flow Finset
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open Slot (Mass Room)
open Initial.Place (Invariant)
open Report (Step Active Mode)
open Placement (Layout)
open Local (letter multiply)
open Initial.Step (stage level mask)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open MvPowerSeries
open scoped Classical

variable {κ A Θ : Type} [Fintype A] [Fintype Θ]
    {F : Network.Flow.Frame κ} {u v b γ Δ σ : ℝ} {n m : ℕ} {η : Wide}
    {P : Probes n F u} {Q : Probes n F v} {R : Family → Jet ℂ n}
    (S : Report.Step F u Δ σ m A Θ) (H : Report.Region S.grading u v S.r b)
    (s : Active m S.r) (j : Fin s.val.card → Mode A)
local notation "I" => Fin s.val.card
local notation "E" => (A → Mass F u)

open Filter
open scoped Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι] {Z : ι → MvPowerSeries ι ℝ}
    {M : ℕ} (hn : n ≤ M) (ψ : QuotientRing ι Z M →ₐ[ℝ] RealJet n)
    {y : (ι → ℝ) → Table.Map F.Tone} {U : (ι → ℝ) → A → Mass F u}
    (hy : AnalyticAt ℝ y 0) (hy₀ : y 0 = S.op.base) (hu : AnalyticAt ℝ U 0)

include hu

omit [DecidableEq ι] in
theorem letter_analytic (c : A) : AnalyticAt ℝ (fun z => U z c) 0 :=
  ((ContinuousLinearMap.proj c : E →L[ℝ] Mass F u).analyticAt _).comp hu

omit [DecidableEq ι] in
theorem bundle_analytic (i : Child m S.r) : AnalyticAt ℝ (fun z => bundle S (U z) s j i) 0 :=
  Finset.analyticAt_fun_sum _ fun a _ =>
    (analyticAt_const (v := weight s S.mark j i a)).smul (letter_analytic hu a)

theorem raw_eq (a : Mode A) :
    expand hn ψ (fun z => Initial.Step.raw S.mark (U z) a) =
      mode S hn ψ y (expand hn ψ U) 0 a := by
  cases a with
  | inl c =>
    have hc := (Report.colors S.mark (F := F) (u := u)).analyticAt (U 0) |>.comp hu
    simp_rw [Initial.Step.raw_color]
    rw [mode,ite_eq_left rfl]
    change expand hn ψ (fun z => (Report.colors S.mark ∘ U) z c) = _
    rw [expand_letter hn ψ hc,expand_map hn ψ hu]
    rfl
  | inr a =>
    simp_rw [Initial.Step.raw_letter]
    exact expand_letter hn ψ hu a

theorem bundle_data (ht : ∀ᶠ z in 𝓝 0, ∑ a, U z a = Report.vacuum F u η) :
    (fun i => expand hn ψ (fun z => bundle S (U z) s j i)) =
      Function.extend (index s) (dataAt S s j hn ψ y (expand hn ψ U) ∅)
        (fun _ => Power.pure 1 (Report.vacuum F u η)) := by
  funext i
  by_cases he : ∃ l, index s l = i
  · obtain ⟨l,rfl⟩ := he
    rw [(index_inj s).extend_apply,dataAt,Initial.Step.empty_level]
    simp_rw [bundle_index]
    exact raw_eq S hn ψ hu _
  rw [Function.extend_apply' _ _ _ he,← expand_const hn ψ]
  refine expand_congr hn ψ (bundle_analytic S s j hu i) ?_
  filter_upwards [ht] with z hz
  simp only [bundle,weight,Function.extend_apply' _ _ _ he,Pi.one_apply,one_smul,hz]

include hy hy₀

omit [DecidableEq ι] in
theorem combined_analytic (d : ℕ) (a : Mode A) :
    AnalyticAt ℝ (fun z => S.combined (y z) (U z) d a) 0 := by
  have hc := (Report.colors S.mark (F := F) (u := u)).analyticAt (U 0) |>.comp hu
  cases a with
  | inr a =>
    simp_rw [S.combined_letter]
    exact letter_analytic hu a
  | inl c =>
    by_cases h : d = 0
    · subst d
      simp_rw [S.combined_zero]
      exact ((ContinuousLinearMap.proj c : (Fin 2 → Mass F u) →L[ℝ] Mass F u).analyticAt _).comp hc
    simp_rw [S.combined_color _ _ h]
    exact analytic_apply ((compress_analytic S.op c d).comp_of_eq hy hy₀) hc

theorem combined_eq (d : ℕ) (a : Mode A) :
    expand hn ψ (fun z => S.combined (y z) (U z) d a) =
      mode S hn ψ y (expand hn ψ U) d a := by
  cases a with
  | inr a =>
    simp_rw [S.combined_letter]
    exact expand_letter hn ψ hu a
  | inl c =>
    by_cases h : d = 0
    · subst d
      have he := raw_eq S hn ψ (y := y) hu (.inl c)
      simp_rw [Initial.Step.raw_color] at he
      simp_rw [S.combined_zero]
      exact he
    have hc := (Report.colors S.mark (F := F) (u := u)).analyticAt (U 0) |>.comp hu
    have ha := (compress_analytic S.op c d).comp_of_eq hy hy₀
    have he := apply_expand hn ψ ha hc
    rw [expand_map hn ψ hu] at he
    rw [mode,ite_eq_right h]
    simp_rw [S.combined_color _ _ h]
    exact he.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Full.Step
end
