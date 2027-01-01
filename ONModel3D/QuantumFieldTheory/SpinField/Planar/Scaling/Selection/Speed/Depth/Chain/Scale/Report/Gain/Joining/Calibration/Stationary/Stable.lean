module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Stationary.Ready
import Mathlib.Tactic.Linarith

/-! Retain the domain of contraction and both physical starting graphs.
Its common radius is chosen before the block depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Stationary

open Filter Network Network.Flow
open Letter.Period.Magnetic.Report
open Speed.Depth.Chain.Lookup.Symmetry
open Network.Flow.Slot (Mass)
open scoped Classical Topology

variable {κ A Θ : Type} [Fintype A] [Fintype Θ] {F : Frame κ} {u Δ σ : ℝ} {m : ℕ}
    {a r D α ε K : ℝ} {P : (A → Mass F u) →L[ℝ] (A → Mass F u)}
    {S : Step F u Δ σ m A Θ}

local notation "X" => Table.Map F.Tone
local notation "Y" => (A → Mass F u)

def Stable (S : Step F u Δ σ m A Θ) (P : Y →L[ℝ] Y) (y z : Y) (U : X → Y) : Prop :=
  ∃ (s : Set Y) (ε : ℝ), Contract (S.action P S.op.base) s S.observe ε ∧
    y ∈ s ∧ z ∈ s ∧ U S.op.base ∈ s

theorem enlarged (h : S.Estimate D α) (hP : ‖P‖ ≤ 1) (hr : 0 < r)
    (T : Trial S.observe a) (hk : S.bound D (scalarSize a r) α ≤ K)
    (ht : Interval.Estimate a r (fun s => S.observe (S.action P S.op.base (T.line s)))) :
    Comparison T (S.first P) (S.residual P) (S.action P S.op.base) r K
      (S.errorBound D α (T.radius r K)) := by
  have hk' := (h.bound_nonneg (one_pos.trans_le (scalarSize_one (a := a) hr.le))).trans hk
  refine ⟨hr,hk',S.action_at P,fun _ _ hs ht' => ?_,fun _ _ => ?_,ht⟩
  · exact (h.first hP hr.le hs ht').mono (abs_nonneg _) hk
  exact h.residual hP ((le_add_of_nonneg_left hk').trans (T.large hr.le _))

theorem stable_uniform (B : ℝ → ℝ) (hσ : 0 < σ) (hP : ‖P‖ ≤ 1) (hr : 0 < r)
    (ha : r < a) {L : Y →L[ℝ] ℝ} (T : Trial L a) (D α : ℝ) (Z : Y) (hZ : L Z = a) :
    ∃ K ≥ (1:ℝ), ∀ᶠ m : ℕ in atTop, ∀ (Θ : Type) (_ : Fintype Θ) (S : Step F u Δ σ m A Θ),
      S.Estimate D α → (∀ M, S.bound D M α = B M) → S.observe = L →
      Interval.Estimate a r (fun s => L (S.action P S.op.base (T.line s))) →
      ∃ U, S.Branch P T.base U ∧ ‖U S.op.base‖ ≤ K ∧ a-r ≤ |L (U S.op.base)| ∧
        Attracts S P T.base U ∧ Stable S P T.base Z U := by
  let d := max (B (scalarSize a r)) ‖Z‖
  let C := ‖L‖ + 1
  have hd : 0 ≤ d := (norm_nonneg _).trans (le_max_right _ _)
  obtain ⟨ε,_,he⟩ := T.tolerance hr hd
  have hv := ((saving_zero hσ).const_mul (B (C*T.radius r d))).mul_const C
  rw [mul_zero,zero_mul] at hv
  refine ⟨T.radius r d,(le_add_of_nonneg_left hd).trans (T.large hr.le _),?_⟩
  filter_upwards [hv.eventually he] with m hm Θ _ S hs hb hL ht
  subst L
  have hk : S.bound D (scalarSize a r) α ≤ d := by rw [hb]; exact le_max_left _ _
  have hc := enlarged hs hP hr T hk ht
  have ht' : T.Tolerance r d (S.errorBound D α (T.radius r d)) ε := by
    rw [Step.errorBound,hb]
    exact hm
  have h₁ := hc.contract ht'
  have h₂ := T.base_mem hr hd
  obtain ⟨U,hU,hu,hf,hw,hz⟩ := h₁.branch h₂ (S.analytic_action P)
  refine ⟨U,⟨hU,hf,hw,hz⟩,hu.1,?_,?_,_,ε,h₁,h₂,?_,hu⟩
  · have hl : a-r ≤ S.observe (U S.op.base) := by linarith only [(abs_le.mp hu.2).1]
    rwa [abs_of_pos ((sub_pos.mpr ha).trans_le hl)]
  · intro w hw' heq
    apply h₁.nearby_orbit hu (S.analytic_action P) hU.continuousAt hw' hf
    rw [heq]
    exact hw
  refine ⟨(le_max_right _ _).trans ((le_add_of_nonneg_right zero_le_one).trans
    (T.large hr.le d)),?_⟩
  simpa only [hZ,sub_self,abs_zero] using hr.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Stationary
end
