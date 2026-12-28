module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Bound
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith

/-! Recover uniform bounds on the physical diagonal after passing
to a second angular table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter MeasureTheory Set
open scoped Topology

variable {X : Type*} [TopologicalSpace X] {Y : ℝ → X} {K : Set X}
  {S : ℝ → X → X} {m δ : X → ℝ} {V : ℕ → ℝ → ℝ → ℝ} {C : ℝ}

/-- A variable bounded potential is sufficient for a common diagonal
ceiling. There is no stationarity hypothesis on the cluster set. -/
theorem diagonal_of_pair (hc : Trajectory Y K)
    (hi : Increment K S m δ) (hv : PairLimit Y K S m V)
    (ho : ∀ i j : ℕ, i ≤ j → ∀ x y, V j x y ≤ V i x y)
    (hb : ∀ P ∈ K, |m P| ≤ C) : Diagonal V (C + 1) := by
  have select (t : ℕ → ℝ) (ht : Tendsto t atTop atTop) :
      ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ᶠ j in atTop, ∀ᶠ n in atTop,
        |V j (t (σ n)) (t (σ n))| ≤ C + 1 := by
    obtain ⟨P, hP, σ, hσ, hy⟩ := hc.extract ht
    refine ⟨σ, hσ, ?_⟩
    filter_upwards [hv _ _ hP (ht.comp hσ.tendsto_atTop) hy 0 1 zero_lt_one] with j hj
    filter_upwards [hj] with n hn
    have h := hn 0 0 (by simp) (by simp)
    simp only [Function.comp_apply, add_zero, add_self_div_two, hi.value_zero hP] at h
    have hh := (abs_sub_abs_le_abs_sub _ _).trans h.le
    linarith only [hh, hb P hP]
  have low (k : ℕ) : ∀ᶠ s in atTop, -(C + 1) ≤ V k s s := by
    by_contra hn
    obtain ⟨t, ht, hbad⟩ := exists_seq_forall_of_frequently (not_eventually.mp hn)
    obtain ⟨σ, _, hs⟩ := select t ht
    obtain ⟨j, hj, hkj⟩ := (hs.and (eventually_ge_atTop k)).exists
    obtain ⟨i, hi'⟩ := hj.exists
    exact hbad (σ i) ((abs_le.mp hi').1.trans (ho k j hkj _ _))
  have high : ∃ k, ∀ᶠ s in atTop, V k s s ≤ C + 1 := by
    by_contra hn
    choose t ht hh using fun k : ℕ =>
      frequently_atTop.mp (not_eventually.mp (not_exists.mp hn k)) (k : ℝ)
    obtain ⟨σ, hσ, hs⟩ := select t (tendsto_atTop_mono ht tendsto_natCast_atTop_atTop)
    obtain ⟨j, hj⟩ := hs.exists
    obtain ⟨i, hi', hji⟩ := (hj.and (hσ.tendsto_atTop.eventually_ge_atTop j)).exists
    exact hh (σ i) ((ho _ _ hji _ _).trans (abs_le.mp hi').2)
  obtain ⟨k, hk⟩ := high
  filter_upwards [eventually_ge_atTop k] with j hj
  filter_upwards [low j, hk] with s hl hu
  exact abs_le.mpr ⟨hl, (ho _ _ hj _ _).trans hu⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
