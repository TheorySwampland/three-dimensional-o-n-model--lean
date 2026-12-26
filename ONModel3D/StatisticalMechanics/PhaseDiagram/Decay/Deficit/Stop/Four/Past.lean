module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Four.Exposure
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.One.Observed

/-! Pre-step scalar tests depend only on the reports already observed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Four

open MeasureTheory Finset Ladder Endpoint
open Walk (Entry)
open Ladder.Insert (Scale)
open Report (Record Known)
open Joint (Mark)
open scoped Classical

variable {V Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {K J m : ℕ}
  {T : Walk μ K} {S : Low.Stop T} [Fintype V] [DecidableEq V]
  {Λ : Scale V} {B : One.Column S V} {ξ : Record K}

section

variable (T : Walk μ K) (Q : V → Ω → ℝ) (c : Cell J K V → ℝ)

/-- The path before imposing the common stopping rule. -/
def before (k : ℕ) (ξ : Record K) :=
  Report.vector Report.final c Report.table (T.single Q (fun _ => 1)) k ξ

/-- The scalar innovation before imposing the common stopping rule. -/
def raw (k : Fin K) (ξ : Record K) := Report.shift Report.final c Report.table
  (fun i ξ x => (Report.sign (ξ i) - T.drift i ξ) * T.glow Q (fun _ => 1) i ξ x) k ξ

/-- The square function of the innovations strictly before an observation. -/
def prior (k : ℕ) (ξ : Record K) := ∑ i : Fin K with i.val < k, ‖raw T Q c i ξ‖^2

omit [Fintype V] [DecidableEq V] in
theorem before_known (k : ℕ) : Known k (before T Q c k) := by
  intro ξ η hs
  ext a
  simp only [before,Report.vector,T.known_single Q (fun _ => 1) _ ξ η (hs.mono (min_le_left _ _))]

omit [DecidableEq V] in
theorem prior_known (k : ℕ) : Known k (prior T Q c k) := by
  intro ξ η hs
  refine sum_congr rfl fun i hi => ?_
  have hl := (mem_filter.mp hi).2
  have hh := hs.mono hl.le
  simp only [raw,Report.shift,hs i hl,Low.drift_known T i ξ η hh,
    T.known_glow Q (fun _ => 1) i ξ η hh]

end

variable (c : Cell J K V → ℝ) (hF : B.F = fun _ => 1)
include hF

omit [DecidableEq V] [Fintype V] in
theorem before_eq {k : ℕ} (hk : k ≤ S.time ξ) :
    before T B.Q c k ξ = B.path c k ξ := by
  ext a
  simp only [before,Report.vector,One.Column.path,One.Column.read,hF,
    min_eq_left ((min_le_left k _).trans hk)]

omit [DecidableEq V] [Fintype V] in
theorem raw_eq {k : Fin K} (hk : k.val < S.time ξ) :
    raw T B.Q c k ξ = B.noise c k ξ := by
  ext a
  simp only [raw,One.Column.noise,Report.shift,One.Column.shock,One.Column.glow,hF,
    Low.upTo_of_lt hk,Chance.noise_eq,Low.Stop.chance]

omit [DecidableEq V] in
theorem prior_eq {k : ℕ} (hk : k ≤ S.time ξ) :
    prior T B.Q c k ξ = ∑ i : Fin K with i.val < k, ‖B.noise c i ξ‖ ^ 2 :=
  sum_congr rfl fun _ hi => by rw [raw_eq c hF ((mem_filter.mp hi).2.trans_le hk)]

omit [DecidableEq V] in
theorem prior_stop :
    prior T B.Q c (S.time ξ) ξ = B.pulse c ξ ^ 2 := by
  rw [prior_eq c hF le_rfl,One.Column.pulse,Report.variation,
    Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
  refine sum_subset (filter_subset _ _) fun k _ hk => ?_
  have h : ¬ k.val < S.time ξ := fun ht => hk (mem_filter.mpr ⟨mem_univ _,ht⟩)
  have he : B.noise c k ξ = 0 := by
    ext a
    simp [One.Column.noise,Report.shift,One.Column.shock,One.Column.glow,Low.upTo_of_ge h]
  simp [he]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Four
end
