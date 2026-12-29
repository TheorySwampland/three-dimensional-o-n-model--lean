module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Opening.Crossing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Volume
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Points at exceptional heights are put back last. They may be
read in any order since the cube bound allows any planar prior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Opening

open Filter MeasureTheory StatisticalMechanics
open Stress.Fixed.Construction.Displacement.Report (Layer.cmi)
open Arm.Opening.Guard (Flat spot mem_cube successive le_spot)
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {ω : Circle × ℂ}
    {u t ε : ℝ} {J P Q : Finset Site}

def pin (ω : Circle × ℂ) (u : ℝ) (P : Finset Site) (t : ℝ) : Finset Site :=
  P.filter fun x => |(spot ω x).im - t| ≤ 2*u

private theorem pin_diameter (hp : Flat P) (hr : ∀ x ∈ P, |(spot ω x).re| ≤ u)
    {x y : Site} (hx : x ∈ pin ω u P t) (hy : y ∈ pin ω u P t) :
    ‖x-y‖ ≤ 6*u := by
  obtain ⟨hx,h₁⟩ := Finset.mem_filter.mp hx
  obtain ⟨hy,h₂⟩ := Finset.mem_filter.mp hy
  refine (le_spot ω ((hp x hx).trans (hp y hy).symm)).trans
    ((Complex.norm_le_abs_re_add_abs_im _).trans ?_)
  rw [Complex.sub_re,Complex.sub_im]
  have h₃ := abs_sub (spot ω x).re (spot ω y).re
  have h₄ := abs_sub_le (spot ω x).im t (spot ω y).im
  rw [abs_sub_comm t] at h₄
  linarith only [h₁,h₂,h₃,h₄,hr x hx,hr y hy]

theorem pin_bound {m : ℕ} (hε : 0 < ε) (hu : 1 ≤ u)
    (hc : ∀ (o : Site) (I D E : Finset Site), Flat I →
      D ⊆ move o (box ⌈6*u⌉₊) → Disjoint E (move o (box (m*⌈6*u⌉₊))) →
        Layer.cmi ν I D E ≤ ε)
    (hj : Flat J) (hp : Flat P) (hr : ∀ x ∈ P, |(spot ω x).re| ≤ u)
    (hq : ∀ x ∈ P, ∀ y ∈ Q, 7*((m:ℝ)+1)*u ≤ ‖x-y‖)
    (H : Finset ℝ) :
    Layer.cmi ν J (H.biUnion (pin ω u P)) Q ≤ H.card*ε := by
  have h₀ : 0 < u := zero_lt_one.trans_le hu
  induction H using Finset.induction_on with
  | empty => simp [Layer.cmi]
  | @insert t H ht ih =>
    rw [Finset.biUnion_insert, Finset.union_comm, successive,
      Finset.card_insert_of_notMem ht, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    refine add_le_add ih ?_
    rcases (pin ω u P t).eq_empty_or_nonempty with h|⟨o,ho⟩
    · rw [h]
      simp only [Layer.cmi, Finset.union_empty]
      linarith only [hε]
    refine hc o _ _ Q ?_ (fun x hx => mem_cube.mpr
      ((pin_diameter hp hr hx ho).trans (Nat.le_ceil _))) ?_
    · intro x hx
      rcases Finset.mem_union.mp hx with hx|hx
      · exact hj x hx
      obtain ⟨_,_,h⟩ := Finset.mem_biUnion.mp hx
      exact hp x (Finset.mem_filter.mp h).1
    refine Finset.disjoint_left.mpr fun y hy hz => ?_
    have h₁ := hq o (Finset.mem_filter.mp ho).1 y hy
    have h₂ := mem_cube.mp hz
    rw [norm_sub_rev,Nat.cast_mul] at h₂
    have h₃ := (Nat.ceil_lt_add_one (show 0 ≤ 6*u by positivity)).le
    have h₄ : (m:ℝ)*⌈6*u⌉₊ ≤ m*(7*u) :=
      mul_le_mul_of_nonneg_left (by linarith only [h₃,hu]) (Nat.cast_nonneg _)
    linarith only [h₀,h₁,h₂,h₄]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Opening
end
