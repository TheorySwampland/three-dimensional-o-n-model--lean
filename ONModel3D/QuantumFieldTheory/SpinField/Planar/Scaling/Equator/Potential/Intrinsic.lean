module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Column

/-! The profile at time zero gives a bounded upper semicontinuous
potential. Reading it again after shifting the realizing times recovers
the increment formula on the same orbit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter MeasureTheory Set
open scoped Topology

variable {X : Type*} [TopologicalSpace X] {Y : ℝ → X} {K : Set X}
  {S : ℝ → X → X} {δ : X → ℝ} {V : ℕ → ℝ → ℝ → ℝ}
  {D : Delay} {E : Experiment K} {C : ℝ}

/-- Assemble the intrinsic potential from the unknown additive
constants on the extracted realizations. -/
theorem Column.intrinsic (h : Column Y K S δ V D E C) (hy : Trajectory Y K) (hs : Shift Y K S)
    (hz : ∀ P ∈ K, S 0 P = P) :
    ∃ m : X → ℝ, Increment K S m δ ∧ PairLimit Y K S m V ∧
      UpperSemicontinuousOn m K ∧ ∀ P ∈ K, |m P| ≤ C := by
  obtain ⟨F, hF⟩ := h.profiles hy
  let m P := F P 0
  have he (P : X) (hP : P ∈ K) (s : ℝ) : m (S s P) = F P s := by
    simpa only [add_zero] using h.translate hy hs hF hP s 0
  have hi : Increment K S m δ := by
    refine ⟨fun _ hP => hs.invariant hy hP, ?_, h.lower, ?_, ?_⟩
    · intro P hP
      have hpos := (hF P hP).1.nonneg 0
      rw [speed, hz P hP] at hpos
      exact nonneg_of_mul_nonneg_right hpos Real.pi_pos
    · intro P hP a b
      have hi := ((hF P hP).1.integrable a b).const_mul Real.pi⁻¹
      simpa only [speed, ← mul_assoc, inv_mul_cancel₀ Real.pi_ne_zero, one_mul] using hi
    · intro P hP s
      rw [he P hP]
      simpa only [speed, intervalIntegral.integral_const_mul] using (hF P hP).1.primitive s
  have hp : PairLimit Y K S m V := by
    intro t P hP ht hl
    simp_rw [he P hP]
    exact h.reads hP (hF P hP).1 (hF P hP).2 ht hl
  exact ⟨m, hi, hp, upper_initial h.nonneg (fun P hP => (hF P hP).1)
    (fun P hP => (hF P hP).2), fun P hP => (hF P hP).1.bound 0⟩

/-- The angular table alone fixes the potential on the magnetic cluster
set. No values outside that set enter this uniqueness statement. -/
theorem unique {m m' δ' : X → ℝ} (hy : Trajectory Y K)
    (hi : Increment K S m δ) (hp : PairLimit Y K S m V)
    (hi' : Increment K S m' δ') (hp' : PairLimit Y K S m' V) :
    EqOn m m' K := by
  intro P hP
  obtain ⟨t, ht, hl⟩ := (hy.mem P).mp hP
  have ha : Reads V t (fun s => m (S s P)) := hp t P hP ht hl
  have hb : Reads V t (fun s => m' (S s P)) := hp' t P hP ht hl
  exact (hi.value_zero hP).symm.trans ((congrFun (ha.unique hb) 0).trans (hi'.value_zero hP))

omit [TopologicalSpace X] in
/-- A uniform bound on the profiles bounds the total increment along
every real interval, independently of its length. -/
theorem total {m : X → ℝ} (hi : Increment K S m δ) (hb : ∀ P ∈ K, |m P| ≤ C)
    {P : X} (hP : P ∈ K) (a b : ℝ) :
    |Real.pi * ∫ u in a..b, δ (S u P)| ≤ C + C := by
  have he := hi.change hP a b
  rw [eq_sub_iff_add_eq'.mpr he.symm]
  exact (abs_sub _ _).trans (add_le_add (hb _ (hi.invariant P hP b))
    (hb _ (hi.invariant P hP a)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
