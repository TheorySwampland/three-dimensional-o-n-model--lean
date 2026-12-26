module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Information.High

/-! A budget for the groups of binary probes already present in a record.
The strength is additive when another group is supplied. See center/adaptive.md (2)–(3). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Information

variable {N : ℕ+} {T κ : Type} [Fintype T] [Fintype κ]

structure Budget (ν : Expectation (T → Spin N)) (A : Set (Spin N → ℝ))
    (D : Channel (T → Spin N) κ) where
  index : Type
  [finite : Fintype index]
  test : index → Spin N → ℝ
  member : ∀ i, test i ∈ A
  fee : index → ℝ
  nonneg : ∀ i, 0 ≤ fee i
  entropy : ∀ (ι : Type) [Fintype ι] (B : Channel (T → Spin N) ι)
    (E : Expectation (T → Spin N)),
      (D.tensor B).entropy E ≤ B.entropy E + 2 * ∑ i, fee i *
        ∑ t, (D.tensor B).gain E (centered ν (signal (test i) t))

attribute [instance] Budget.finite

namespace Budget

variable {ν : Expectation (T → Spin N)} {A : Set (Spin N → ℝ)}
  {D : Channel (T → Spin N) κ} (q : Budget ν A D)

def strength : ℝ := ∑ i, q.fee i

theorem strength_nonneg : 0 ≤ q.strength := Finset.sum_nonneg fun i _ => q.nonneg i

def zero (ν : Expectation (T → Spin N)) (A : Set (Spin N → ℝ)) :
    Budget ν A (Channel.trivial (T → Spin N)) where
  index := Empty
  test := Empty.elim
  member i := i.elim
  fee := Empty.elim
  nonneg i := i.elim
  entropy _ _ B E := by simp [Channel.trivial_tensor]

theorem strength_zero : (zero ν A).strength = 0 := by
  change ∑ i : Empty, (i.elim : ℝ) = 0
  exact Finset.sum_eq_zero fun i _ => i.elim

variable [DecidableEq T] {F : Spin N → ℝ} {l : ℝ} (hF : F ∈ A) (hc : Continuous F)
  (hl : ∀ u, |l * F u| ≤ 1 / 2)

/-- Append one group to an existing collection. -/
def append : Budget ν A
    (D.tensor (group ν (continuous_signal hc) (fun _ _ => hl _))) where
  index := Option q.index
  test i := Option.elim i F q.test
  member i := by cases i with
    | none => exact hF
    | some j => exact q.member j
  fee i := Option.elim i (l ^ 2) q.fee
  nonneg i := by cases i with
    | none => exact sq_nonneg _
    | some j => exact q.nonneg j
  entropy ι _ B E := by
    let U := group ν (continuous_signal hc) (fun _ _ => hl _)
    have h₁ := q.entropy _ (U.tensor B) E
    have h₂ := group_entropy ν E (continuous_signal hc) (fun _ _ => hl _) B
    have h₃ (t : T) : (U.tensor B).gain E (centered ν (signal F t)) ≤
        (D.tensor (U.tensor B)).gain E (centered ν (signal F t)) := by
      rw [Channel.gain_comm D]
      exact Channel.gain_tensor_le _ _ _ (continuous_centered ν _ (continuous_signal hc _))
    have h₄ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ) fun t _ => h₃ t)
      (by positivity : 0 ≤ 2 * l ^ 2)
    rw [Fintype.sum_option]
    simp only [Channel.entropy_assoc, Channel.gain_assoc, Option.elim_none, Option.elim_some]
    dsimp [U] at h₁ h₄
    linarith

theorem strength_append : (q.append hF hc hl).strength = q.strength + l ^ 2 := by
  change (∑ i : Option q.index, Option.elim i (l ^ 2) q.fee) = _
  rw [Fintype.sum_option]
  exact add_comm _ _

end Budget

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Information
end
