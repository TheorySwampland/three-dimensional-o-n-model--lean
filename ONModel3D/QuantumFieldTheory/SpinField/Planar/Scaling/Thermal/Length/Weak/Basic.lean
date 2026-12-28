module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Gate

/-! A finite-scale bound without any assumption on the exterior.
Every possible entrance vertex is paid for by its intact diagonal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open NonGaussian NonGaussian.Bridge
open Ring.Patch (fixed)

variable {V E α : Type} [Fintype E] [Fintype V] [DecidableEq V] (g : Bridge.Graph V E)
    (x : V) (S : Finset V)

theorem fixed_nonneg : 0 ≤ fixed g x S := by
  rw [← response_eq_fixed]
  exact response_nonneg ..

/-- Only one copy of a possibly repeated test site is needed. -/
theorem fixed_sum (T : Finset α) (F : α → V) (hs : ∀ y ∈ S, ∃ i ∈ T, F i = y) :
    fixed g x S ≤ ∑ i ∈ T, response g 1 x (F i) := by
  have he (j : V) (hj : j ∈ S) (q : V → ℝ) (hq : 0 ≤ q) (hu : q j = 1) :
      1 ≤ ∑ i ∈ T, response g q j (F i) := by
    obtain ⟨i,hi,rfl⟩ := hs j hj
    exact le_trans (by rw [response_self g hq,hu])
      (Finset.single_le_sum (f := fun k => response g q (F i) (F k))
        (fun _ _ => response_nonneg ..) hi)
  by_cases hx : x ∈ S
  · exact (fixed_le_one g S x).trans (he x hx 1 zero_le_one rfl)
  rw [← one_mul (fixed ..), ← one_mul (∑ i ∈ T, response g 1 x (F i))]
  refine fixed_first g S (A := (· ∈ S)) (fun _ h => h) hx zero_le_one zero_le_one T F
    fun j q hq => ?_
  rw [one_mul,one_mul]
  exact (fixed_le_one _ S j).trans (he j hq.inside q hq.nonnegative (hq.intact j hq.inside))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak
