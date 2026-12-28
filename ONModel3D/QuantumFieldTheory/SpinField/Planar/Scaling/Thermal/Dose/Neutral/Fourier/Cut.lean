module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Fourier.Projection

/-! Peel off one positive and one negative leg, keeping the
original order of the remaining neutral word. The companion
configuration changes exactly those two signs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Fourier

open Critical QFTInfra.Foundation QFTInfra.CFT Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open Stress.Insertion.Radial
open Stress.Geometry
open Leg (Magnetic Geometry)
open Uniqueness.Rank.Radial hiding step
open Crossing (Spectrum)
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Δ d : ℝ} {m k : ℕ}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Q : FieldLaw 2} {μ : Spectrum}

variable {a : Label (k+1)}

structure Cut (a : Label (k+1)) where
  left : Fin (2*(k+1)+2)
  right : Fin (2*(k+1)+1)
  plus : a.q left = true
  minus : a.q (left.succAbove right) = false

theorem cut (a : Label (k+1)) : Nonempty (Cut a) := by
  have hz := a.neutral
  have hp : ∃ i, a.q i = true := by
    by_contra! h
    have he (i) : a.q i = false := Bool.eq_false_of_not_eq_true (h i)
    simp [charge,he,sign] at hz
    omega
  have hn : ∃ j, a.q j = false := by
    by_contra! h
    have he (j) : a.q j = true := Bool.eq_true_of_not_eq_false (h j)
    simp [charge,he,sign] at hz
    omega
  obtain ⟨i,hi⟩ := hp
  obtain ⟨j,hj⟩ := hn
  have hji : j ≠ i := by intro he; rw [he,hi] at hj; contradiction
  change Fin (2*(k+1)+2) at i j
  obtain ⟨t,ht⟩ := Fin.exists_succAbove_eq hji
  exact ⟨⟨i,t,hi,(congrArg a.q ht).trans hj⟩⟩

namespace Cut

variable (c : Cut a)

def skip := c.left.succAbove ∘ c.right.succAbove

def pair : Label 0 where
  p := ![a.p c.left,a.p (c.left.succAbove c.right)]
  good := by
    refine ⟨Matrix.injective_pair_iff_ne.mpr (a.good.1.ne (Fin.succAbove_ne _ _).symm),?_,?_⟩
    · intro i
      fin_cases i <;> exact a.good.2.1 _
    intro i
    fin_cases i <;> exact a.good.2.2 _
  q := ![true,false]
  neutral := by change charge (![true,false] : Fin 2 → Bool) = 0; decide

theorem split (q : Fin (2*(k+1)+2) → Bool) : charge q =
    sign (q c.left) + (sign (q (c.left.succAbove c.right)) + charge (q ∘ c.skip)) := by
  rw [charge,Fin.sum_univ_succAbove _ c.left,Fin.sum_univ_succAbove _ c.right]
  rfl

def rest : Label k where
  p := a.p ∘ c.skip
  good := ⟨a.good.1.comp (Fin.succAbove_right_injective.comp Fin.succAbove_right_injective),
    fun _ => a.good.2.1 _,fun _ => a.good.2.2 _⟩
  q := a.q ∘ c.skip
  neutral := by
    have h := a.neutral
    erw [c.split a.q,c.plus,c.minus] at h
    simpa [sign] using h

def other : Label (k+1) where
  p := a.p
  good := a.good
  q := c.left.insertNth (α := fun _ => Bool) false
    (c.right.insertNth (α := fun _ => Bool) true c.rest.q)
  neutral := by
    erw [c.split]
    simp only [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
    have he : (c.left.insertNth (α := fun _ => Bool) false
        (c.right.insertNth (α := fun _ => Bool) true c.rest.q)) ∘ c.skip = c.rest.q := by
      funext i
      simp [skip]
    rw [he,c.rest.neutral]
    decide

end Cut

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Fourier
end
