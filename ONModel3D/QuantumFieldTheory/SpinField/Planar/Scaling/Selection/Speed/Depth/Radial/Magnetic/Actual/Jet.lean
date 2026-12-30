module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Row
import Mathlib.Tactic.Abel

/-! A word-law approximation in detector coordinates supplies both
Taylor equations, using the actual normalization at the next layer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Row

open Asymptotics Filter Finset Reference Meet Meet.Posterior Meet.Trajectory Meet.Reading

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {B : Reading.Tests A E}

theorem forward_jet (r : ℕ → Row B X) (D : Detector A X) (k : ℕ) (y : ℕ → X) (s : ℕ) :
    jet (fun t => (r t).forward D) k y s =
      B.cylinders.operator D (jet (fun t => (r t).terms) k y s) := by
  rw [jet_eq_sum,jet_eq_sum,map_sum]
  rfl

theorem posterior_jet (r : ℕ → Row B X) (u : ℕ → E →L[ℝ] ℝ)
    (k : ℕ) (y : ℕ → X) (s : ℕ) {d : E →L[ℝ] ℝ} (hd : d B.one = 1) :
    jet (fun t => (r t).posterior (u t)) k y s d =
      u s + jet (fun t => (r t).terms) k y s := by
  simp only [jet_eq_sum,term,_root_.sum_apply,posterior_apply,hd,one_smul,law,
    FormalMultilinearSeries.add_apply,_root_.add_apply,sum_add_distrib]
  congr 1
  rw [sum_range_succ']
  simp only [constFormalMultilinearSeries_apply_succ,_root_.zero_apply,sum_const_zero,zero_add]
  rfl

/-- A finite-order approximation of the uncorrected law difference
at every logarithmic position. -/
def Expands (l : Filter ℕ) (a : ℕ → ℝ) (R : ℕ → ℤ → Row B X)
    (v : ℕ → ℤ → X) (u : ℕ → ℤ → E →L[ℝ] ℝ) : Prop :=
  ∀ i : Position l a, ∀ m : ℕ, ∃ k ≥ m,
    (fun s => u s (i.val s) - jet (fun t => (R t (i.val t)).terms) k
      (fun t => v t (i.val t)) s) =O[l] fun s => a s ^ m

variable [MeasurableSpace A] [MeasurableSingletonClass A] {z : ℕ → ℤ → Letters A}
    {l : Filter ℕ} {a : ℕ → ℝ} {R : ℕ → ℤ → Row B X} {v : ℕ → ℤ → X}
    {u d : ℕ → ℤ → E →L[ℝ] ℝ} {D : Detector A X}

theorem Expands.taylor (h : Expands l a R v u) (Q : ∀ s i, Sample B (z s i))
    (hv : ∀ i : Position l a, ∀ᶠ s in l, v s (i.val s+1) = B.cylinders.operator D (u s (i.val s)))
    (hd : ∀ s i, d s i B.one = 1)
    (he : ∀ i : Position l a, ∀ m : ℕ,
      (fun s => d s (i.val s) - (laws Q s (i.val s) + u s (i.val s))) =O[l] fun s => a s ^ m) :
    (base Q R D).Taylor l a v d := by
  intro i m
  obtain ⟨k,hk,ht⟩ := h i m
  refine ⟨k,hk,?_,?_⟩
  · refine (((B.cylinders.operator D).isBigO_comp _ l).trans ht).congr' ?_ EventuallyEq.rfl
    filter_upwards [hv i] with s hs
    rw [hs,map_sub]
    exact congrArg (B.cylinders.operator D (u s (i.val s)) - ·)
      (forward_jet (fun t => R t (i.val t)) D k _ s).symm
  refine ((he i m).add ht).congr_left fun s => ?_
  simp only [base,posterior_jet _ _ _ _ _ (hd _ _),laws]
  abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Row
end
