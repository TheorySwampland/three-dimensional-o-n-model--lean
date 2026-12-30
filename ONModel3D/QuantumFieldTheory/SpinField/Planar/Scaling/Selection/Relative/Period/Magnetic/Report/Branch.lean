module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Report.Projected
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Report.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Report.Implicit
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Fix the trial interval before taking the lattice width large.
A successful scalar trial then gives the analytic alphabet vector
and identifies its stationary value by iteration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Report

open Network Network.Flow
open Flow.Slot (Mass)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Packing (Grid)
open Finset
open scoped Classical

variable {κ A Θ : Type} [Fintype A] [Fintype Θ] {F : Frame κ} {u Δ σ : ℝ} {m : ℕ}
local notation "X" => Table.Map F.Tone
local notation "W" => Mass F u
local notation "Y" => (A → W)
open Filter Speed.Depth.Chain.Lookup.Symmetry
open scoped Topology

variable {D α a r ε : ℝ}

theorem saving_zero (hσ : 0 < σ) : Tendsto (fun m => saving m σ) atTop (𝓝 0) := by
  have hw : Tendsto width atTop atTop :=
    tendsto_atTop_mono (fun n => show id n ≤ width n by unfold id width; omega) tendsto_id
  exact (tendsto_rpow_neg_atTop hσ).comp (tendsto_natCast_atTop_atTop.comp hw)

namespace Step

variable (S : Step F u Δ σ m A Θ)
local notation "Sites" => Active m S.r

def Branch (P : Y →L[ℝ] Y) (y : Y) (U : X → Y) : Prop :=
  AnalyticAt ℝ U S.op.base ∧
  (∀ᶠ x in 𝓝 S.op.base, S.action P x (U x) = U x) ∧
  Tendsto (fun n => (S.action P S.op.base)^[n] y) atTop (𝓝 (U S.op.base)) ∧
  ∀ᶠ p : X × Y in 𝓝 (S.op.base,U S.op.base), S.action P p.1 p.2 = p.2 → p.2 = U p.1

variable {S} {P : (A → Mass F u) →L[ℝ] (A → Mass F u)}

theorem Estimate.comparison (h : S.Estimate D α) (hP : ‖P‖ ≤ 1) (hr : 0 < r)
    (T : Trial S.observe a)
    (ht : Interval.Estimate a r (fun s => S.observe (S.action P S.op.base (T.line s)))) :
    let K := S.bound D (scalarSize a r) α
    Comparison T (S.first P) (S.residual P) (S.action P S.op.base) r K
      (S.errorBound D α (T.radius r K)) := by
  have hk := h.bound_nonneg (one_pos.trans_le (scalarSize_one (a := a) hr.le))
  refine ⟨hr,hk,S.action_at P,fun _ _ => h.first hP hr.le,fun _ _ => ?_,ht⟩
  exact h.residual hP ((le_add_of_nonneg_left hk).trans (T.large hr.le _))

theorem Estimate.solve (h : S.Estimate D α) (hP : ‖P‖ ≤ 1) (hr : 0 < r)
    (T : Trial S.observe a)
    (ht : Interval.Estimate a r (fun s => S.observe (S.action P S.op.base (T.line s))))
    (he : let K := S.bound D (scalarSize a r) α
          T.Tolerance r K (S.errorBound D α (T.radius r K)) ε) :
    ∃ U, S.Branch P T.base U := by
  have hc := h.comparison hP hr T ht
  obtain ⟨U,hU,_,hv,hw,hz⟩ := (hc.contract he).branch (T.base_mem hr hc.nonneg)
    (S.analytic_action P)
  exact ⟨U,hU,hv,hw,hz⟩

theorem large (B : ℝ → ℝ) (hσ : 0 < σ) (hP : ‖P‖ ≤ 1) (hr : 0 < r)
    {L : Y →L[ℝ] ℝ} (T : Trial L a) (D α : ℝ) :
    ∀ᶠ m : ℕ in atTop, ∀ (Θ : Type) (_ : Fintype Θ) (S : Step F u Δ σ m A Θ),
      S.Estimate D α → (∀ M, S.bound D M α = B M) → S.observe = L →
      Interval.Estimate a r (fun s => L (S.action P S.op.base (T.line s))) →
      ∃ U, S.Branch P T.base U := by
  let K := max (B (scalarSize a r)) 0
  let C := ‖L‖ + 1
  obtain ⟨ε,_,he⟩ := T.tolerance hr (show 0 ≤ K from le_max_right _ _)
  have hv := ((saving_zero hσ).const_mul (B (C*T.radius r K))).mul_const C
  rw [mul_zero,zero_mul] at hv
  filter_upwards [hv.eventually he] with m hm Θ _ S hs hb hL ht
  subst L
  have hk := hs.bound_nonneg (one_pos.trans_le (scalarSize_one (a := a) hr.le))
  rw [hb] at hk
  have hK : S.bound D (scalarSize a r) α = K := by rw [hb]; exact (max_eq_left hk).symm
  refine hs.solve (ε := ε) hP hr T ht ?_
  dsimp only
  rw [hK,errorBound,hb]
  exact hm

end Step
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Report
end
