module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.JetMotion

/-! Substitution commutes with the full local density since every truncated degree already agrees. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest

open Filter Finset Meet Meet.Reading Meet.Reading.Orbit
open Meet.Reading.Orbit renaming weight → stageWeight
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}

open MvPowerSeries Reference.Action Reference.Action.Series

variable {ι : Type} [Fintype ι] [DecidableEq ι] (e : Estimates hk)
    {a b : ι → MvPowerSeries ι ℝ}

def vectorWeight (x : Series ι (regular hk)) (hx : Series.term 0 x = 0) :=
  boltzmann e (fun d => Series.term d x) hx

omit [Fintype ι] in
theorem weight_jet (x : Series ι (regular hk)) (hx : Series.term 0 x = 0)
    (d : ι →₀ ℕ) (N : ℕ) (hn : d.degree ≤ N) :
    Series.term d (operate (vectorWeight e x hx).operator (Series.embed ⟨_,regular_one e⟩)) =
      Series.term d (operate (jet (fun j => Series.term j x) N) (Series.embed ⟨_,regular_one e⟩)) := by
  rw [operate,lift_embed,operate,lift_embed]
  exact DFunLike.congr_fun (boltzmann_operator e _ hx d N hn) _

theorem weight_motion (ha : ∀ i, constantCoeff (a i) = 0) (hb : ∀ i, constantCoeff (b i) = 0)
    (hab : ∀ i, subst a (b i) = X i) (hba : ∀ i, subst b (a i) = X i)
    (x : Series ι (regular hk)) (hx : Series.term 0 x = 0)
    (hy : Series.term 0 (change b x) = 0) :
    change b (operate (vectorWeight e x hx).operator (Series.embed ⟨_,regular_one e⟩)) =
      operate (vectorWeight e (change b x) hy).operator (Series.embed ⟨_,regular_one e⟩) := by
  apply Series.ext
  intro d
  rw [weight_jet _ _ hy d d.degree le_rfl]
  conv_rhs => rw [← change_embed hb (⟨_,regular_one e⟩ : regular hk)]
  rw [← motion_jet _ _ ha hb hab hba,change_term,change_term]
  refine sum_congr rfl fun c hc => ?_
  have ht : c.degree < d.degree + 1 := by simpa [Series.cutoff] using hc
  rw [weight_jet _ _ hx c d.degree (Nat.le_of_lt_succ ht)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest
end
