module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Area.Cover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Wash.Rounds
import Mathlib.Tactic.Linarith

/-! The exceptional event of a ring is a large contrast of its own
table. A covering history pays for it, so that a comparison of the
inner tables outside this event gives one round of washing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain

open Critical Finset MeasureTheory Reference StatisticalMechanics Meet
open Meet.Reading (project record)
open Recovery.Letter (Word)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A]

/-- Words whose ring table has a contrast above t. -/
def ringEvent (p q : Letters A) (r R : ℕ) (t : ℝ) : Set (Word A R) :=
  {y | t < |contrast (entries p (box R \ box r) (project sdiff_subset y))
    (entries q (box R \ box r) (project sdiff_subset y))|}

omit [Fintype A] in
theorem ringEvent_symm (p q : Letters A) (r R : ℕ) (t : ℝ) :
    ringEvent p q r R t = ringEvent q p r R t := by
  ext y
  unfold ringEvent contrast
  simp only [Set.mem_ofPred_eq]
  rw [← abs_neg,← neg_div,neg_sub,add_comm]

omit [Fintype A] in
theorem ringEvent_reads (p q : Letters A) (r R : ℕ) (t : ℝ) :
    ReadsOn (fun i : ↥(box R) => ¬ i.val ∈ box r)
      fun y => if y ∈ ringEvent p q r R t then 1 else 0 := by
  intro y z h
  have he : project (S := box R \ box r) (T := box R) sdiff_subset y = project sdiff_subset z :=
    funext fun i => h ⟨i.val,sdiff_subset i.property⟩ (mem_sdiff.mp i.property).2
  have hm : y ∈ ringEvent p q r R t ↔ z ∈ ringEvent p q r R t := by
    change t < |contrast (entries p _ (project sdiff_subset y)) (entries q _ (project _ y))| ↔
      t < |contrast (entries p _ (project sdiff_subset z)) (entries q _ (project _ z))|
    rw [he]
  simp only [hm]

variable [MeasurableSingletonClass A]

theorem ringEvent_mass (p q : Letters A) (r R : ℕ) (t : ℝ) :
    (chance p (box R) (ringEvent p q r R t) + chance q (box R) (ringEvent p q r R t))/2 =
      badMass (record p q (box R \ box r)) t := by
  let B : Set (↥(box R \ box r) → A) :=
    {y | t < |contrast (entries p (box R \ box r) y) (entries q (box R \ box r) y)|}
  have hp := chance_pull p (S := box R \ box r) (T := box R) sdiff_subset B
  have hq := chance_pull q (S := box R \ box r) (T := box R) sdiff_subset B
  change (chance p (box R) {y | project sdiff_subset y ∈ B} +
    chance q (box R) {y | project sdiff_subset y ∈ B})/2 = _
  rw [hp,hq]
  unfold chance badMass
  rw [← sum_add_distrib,sum_div]
  rfl

theorem round {y v ε C : ℝ} {J M : ℕ} (hy : 0 < y) (hy' : y ≤ 1/4) (hv' : v ≤ y/10)
    (hε : 0 < ε) (hC : 1 ≤ C) (hM : 1 ≤ M) : ∃ δ > (0:ℝ), δ ≤ 1 ∧
      ∀ d : ℝ, 0 < d → d ≤ δ → ∀ τ : ℝ, 0 ≤ τ → τ+ε ≤ y/10 →
      ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
        (p q : ℕ → Letters A) (i n r R K k : ℕ) (N s E : ℝ),
        N ≤ C*(1-Real.log d)^J*d^(-(2*y+v)) → (k:ℝ) ≤ C*(1-Real.log d)^J*d^(-(ε/2)) →
        Cover (fun j => p (i+j)) (fun j => q (i+j)) n K (record (p i) (q i) (box R \ box r)) N
          (d^(6*(M:ℝ))) (d^(5*y)) (d^(6*(M:ℝ))) k →
        Thin (p i) (q i) r R (ringEvent (p i) (q i) r R (d^(τ+ε)/4)) s E → s ≤ d^τ/2 →
        E ≤ C*d^(5*(M:ℝ)) → Round p q d y v C τ ε n r R K M i := by
  obtain ⟨δ,hδ,hδ',h⟩ := cover_ring (J := J) hy hy' hv' hε hC hM
  refine ⟨δ,hδ,hδ',?_⟩
  intro d hd hdδ τ hτ hτε A _ _ _ p q i n r R K k N s E hN hk hcover hthin hs hE
  refine ⟨_,s,E,hthin,hs,hE,?_⟩
  rw [ringEvent_mass]
  have ht := h d hd hdδ (τ+ε) (add_nonneg hτ hε.le) hτε _ _ n K k _ N hN hk hcover
  have he : τ+ε+ε = τ+2*ε := by ring
  rw [he] at ht
  refine ht.trans (add_le_add (mul_le_mul_of_nonneg_right ?_ ?_) le_rfl)
  · exact le_mul_of_one_le_left (Real.rpow_nonneg hd.le _) hC
  · exact Real.iSup_nonneg fun j => sum_nonneg fun x _ =>
      div_nonneg (add_nonneg measureReal_nonneg measureReal_nonneg) zero_le_two

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain
end
