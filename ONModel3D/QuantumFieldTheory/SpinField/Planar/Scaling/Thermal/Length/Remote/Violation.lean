module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Induction

/-! Failure of the peak estimate supplies arbitrarily large
quotients and prices, with the past controlled in the same
finite volumes as each failure. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote

open Filter

structure Violation (β : Band) (K C : ℝ) (l i : ℕ) : Prop where
  peak : Weak.Peak β i
  fails : ¬ Feasible β K l i
  past : ∀ j < i, Feasible β (C*K) l j

variable {β : Band} {K C : ℝ} {l i : ℕ}

theorem Violation.frequent (h : Violation β K C l i) :
    ∃ᶠ N in atTop, ¬ Uniform (in_band β.property).1.le K N l (2^i) ∧
      ∀ j < i, Uniform (in_band β.property).1.le (C*K) N l (2^j) := by
  refine (not_eventually.mp h.fails).and_eventually ?_
  exact (eventually_all_finite (Set.finite_Iio i)).mpr fun j hj => h.past j hj

theorem violations (hl : 4 ≤ l)
    (hn : ¬ ∃ K R : ℝ, 0 < K ∧ 0 ≤ R ∧ Peaks K R l) :
    ∃ C ≥ (1:ℝ), ∀ A ≥ (0:ℝ), ∃ K ≥ A, ∃ (β : Band) (i : ℕ),
      A < Weak.quotient β (2^i) ∧ Violation β K C l i := by
  classical
  obtain ⟨C,hC,hi⟩ := peak_induction hl
  refine ⟨C,hC,fun A hA => ?_⟩
  obtain ⟨B,hB,h⟩ := hi A hA
  let K := max A B
  have hK : 0 < K := hB.trans_le (le_max_right ..)
  refine ⟨K,le_max_left ..,?_⟩
  by_contra! hh
  refine hn ⟨K,A,hK,hA,h K (le_max_right ..) ?_⟩
  intro β i hp hq he
  by_contra hf
  exact hh β i hq ⟨hp,hf,he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote
