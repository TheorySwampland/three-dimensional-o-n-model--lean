module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Attraction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Report.Ready
import Mathlib.Tactic.Linarith

/-! Keep the domain of the fixed point. Its radius is common to all
sufficiently large parent widths, so it controls both the letter
graphs and the lower bound on the magnetic normalization. -/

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

def Attracts (S : Step F u Δ σ m A Θ) (P : Y →L[ℝ] Y) (y : Y) (U : X → Y) : Prop :=
  ∀ w : X → Y, ContinuousAt w S.op.base → w S.op.base = y →
    ∀ᶠ x in 𝓝 S.op.base, Tendsto (fun n => (S.action P x)^[n] (w x)) atTop (𝓝 (U x))

theorem bounded_attracting (h : S.Estimate D α) (hP : ‖P‖ ≤ 1) (hr : 0 < r)
    (T : Trial S.observe a)
    (ht : Interval.Estimate a r (fun s => S.observe (S.action P S.op.base (T.line s))))
    (he : let B := S.bound D (scalarSize a r) α
          T.Tolerance r B (S.errorBound D α (T.radius r B)) ε) :
    ∃ U, S.Branch P T.base U ∧
      U S.op.base ∈ domain S.observe a r (T.radius r (S.bound D (scalarSize a r) α)) ∧
      Attracts S P T.base U := by
  have hc := h.comparison hP hr T ht
  obtain ⟨U,hU,hu,hv,hw,hz⟩ := (hc.contract he).branch (T.base_mem hr hc.nonneg)
    (S.analytic_action P)
  refine ⟨U,⟨hU,hv,hw,hz⟩,hu,fun w hw' heq => ?_⟩
  apply (hc.contract he).nearby_orbit hu (S.analytic_action P) hU.continuousAt hw' hv
  rw [heq]
  exact hw

theorem bounded (h : S.Estimate D α) (hP : ‖P‖ ≤ 1) (hr : 0 < r)
    (T : Trial S.observe a)
    (ht : Interval.Estimate a r (fun s => S.observe (S.action P S.op.base (T.line s))))
    (he : let B := S.bound D (scalarSize a r) α
          T.Tolerance r B (S.errorBound D α (T.radius r B)) ε) :
    ∃ U, S.Branch P T.base U ∧
      U S.op.base ∈ domain S.observe a r (T.radius r (S.bound D (scalarSize a r) α)) := by
  obtain ⟨U,hU,hu,_⟩ := bounded_attracting h hP hr T ht he
  exact ⟨U,hU,hu⟩

theorem uniform_attracting (B : ℝ → ℝ) (hσ : 0 < σ) (hP : ‖P‖ ≤ 1) (hr : 0 < r)
    (ha : r < a) {L : Y →L[ℝ] ℝ} (T : Trial L a) (D α : ℝ) :
    ∃ K ≥ (1:ℝ), ∀ᶠ m : ℕ in atTop, ∀ (Θ : Type) (_ : Fintype Θ) (S : Step F u Δ σ m A Θ),
      S.Estimate D α → (∀ M, S.bound D M α = B M) → S.observe = L →
      Interval.Estimate a r (fun s => L (S.action P S.op.base (T.line s))) →
      ∃ U, S.Branch P T.base U ∧ ‖U S.op.base‖ ≤ K ∧
        a-r ≤ |L (U S.op.base)| ∧ Attracts S P T.base U := by
  let d := max (B (scalarSize a r)) 0
  let C := ‖L‖ + 1
  have hd : 0 ≤ d := le_max_right _ _
  obtain ⟨ε,_,he⟩ := T.tolerance hr hd
  have hv := ((saving_zero hσ).const_mul (B (C*T.radius r d))).mul_const C
  rw [mul_zero,zero_mul] at hv
  refine ⟨T.radius r d,(le_add_of_nonneg_left hd).trans (T.large hr.le _),?_⟩
  filter_upwards [hv.eventually he] with m hm Θ _ S hs hb hL ht
  subst L
  have hk := hs.bound_nonneg (one_pos.trans_le (scalarSize_one (a := a) hr.le))
  rw [hb] at hk
  have hK : S.bound D (scalarSize a r) α = d := by rw [hb]; exact (max_eq_left hk).symm
  have ht' : T.Tolerance r (S.bound D (scalarSize a r) α)
      (S.errorBound D α (T.radius r (S.bound D (scalarSize a r) α))) ε := by
    rw [hK,Step.errorBound,hb]
    exact hm
  obtain ⟨U,hU,hu,horbit⟩ := bounded_attracting hs hP hr T ht ht'
  rw [hK] at hu
  refine ⟨U,hU,hu.1,?_,horbit⟩
  have hlow : a-r ≤ S.observe (U S.op.base) := by linarith only [(abs_le.mp hu.2).1]
  rwa [abs_of_pos ((sub_pos.mpr ha).trans_le hlow)]

theorem uniform (B : ℝ → ℝ) (hσ : 0 < σ) (hP : ‖P‖ ≤ 1) (hr : 0 < r)
    (ha : r < a) {L : Y →L[ℝ] ℝ} (T : Trial L a) (D α : ℝ) :
    ∃ K ≥ (1:ℝ), ∀ᶠ m : ℕ in atTop, ∀ (Θ : Type) (_ : Fintype Θ) (S : Step F u Δ σ m A Θ),
      S.Estimate D α → (∀ M, S.bound D M α = B M) → S.observe = L →
      Interval.Estimate a r (fun s => L (S.action P S.op.base (T.line s))) →
      ∃ U, S.Branch P T.base U ∧ ‖U S.op.base‖ ≤ K ∧ a-r ≤ |L (U S.op.base)| := by
  obtain ⟨C,hC,h⟩ := uniform_attracting (Δ := Δ) B hσ hP hr ha T D α
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with m hm Θ _ S hs hb hL ht
  obtain ⟨U,hU,hu,hl,_⟩ := hm Θ inferInstance S hs hb hL ht
  exact ⟨U,hU,hu,hl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Stationary
end
