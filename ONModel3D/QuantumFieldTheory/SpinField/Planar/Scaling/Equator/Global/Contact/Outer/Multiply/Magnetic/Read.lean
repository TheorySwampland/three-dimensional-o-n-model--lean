module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Magnetic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Reading.Action

/-! Real cylinder readings form a commuting family on each sample.
The product is supported on the union even when the supports overlap. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply

open Loop.Time.Light Loop.Time.Light.Recover Filter Matrix
open Recovery.Plane.Hole (Reading)
open Recovery.Plane.Hole.Reading (multiplier rowMultiplier)

theorem Reduces.mul {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {V : H →ₗᵢ[ℂ] E} {M : VonNeumannAlgebra H} {X Y : E →L[ℂ] E}
    (hx : Reduces V M X) (hy : Reduces V M Y) : Reduces V M (X * Y) := by
  refine ⟨by rw [hx.left]; exact M.mul_mem hx.mem hy.mem,fun x => ?_,fun x => ?_⟩
  · rw [hx.left,mul_apply_eq_comp,hy.act,hx.act,mul_apply_eq_comp]
  · rw [hx.left,star_mul,star_mul,mul_apply_eq_comp,hx.adj,hy.adj,mul_apply_eq_comp]

namespace Magnetic

def multiply (a b : Reading) : Reading where
  s := a.s ∪ b.s
  f x := a.f (Wave.restrictBits Finset.subset_union_left x) *
    b.f (Wave.restrictBits Finset.subset_union_right x)
  le_one x := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (b.le_one _)).trans (a.le_one _)

theorem value_multiply (a b : Reading) (σ : SpinConfiguration 2) :
    (multiply a b).value σ = a.value σ * b.value σ := rfl

theorem wave_multiply (a b : Reading) (p : Index) (x : UniqueCFT.Entropy.Pattern (Patch.total p)) :
    (multiply a b).wave p x = a.wave p x * b.wave p x := by
  by_cases ha : a.s ⊆ Patch.total p
  · by_cases hb : b.s ⊆ Patch.total p
    · have h : (multiply a b).s ⊆ Patch.total p := Finset.union_subset ha hb
      rw [Reading.wave,Reading.wave,Reading.wave,dite_eq_left h,dite_eq_left ha,dite_eq_left hb]
      rfl
    · have h : ¬ (multiply a b).s ⊆ Patch.total p :=
        fun h => hb (Finset.subset_union_right.trans h)
      rw [Reading.wave,Reading.wave,Reading.wave,dite_eq_right h,dite_eq_right hb,mul_zero]
  · have h : ¬ (multiply a b).s ⊆ Patch.total p :=
      fun h => ha (Finset.subset_union_left.trans h)
    rw [Reading.wave,Reading.wave,dite_eq_right h,dite_eq_right ha,zero_mul]

abbrev op (V : Ultrafilter Index) (a : ℕ → Reading) := Ultra.operator V (multiplier a)

set_option maxHeartbeats 800000 in
theorem op_multiply (V : Ultrafilter Index) (a b : ℕ → Reading) :
    op V (fun n => multiply (a n) (b n)) = op V a * op V b := by
  apply Ultra.operator_mul
  refine .of_forall fun p => ?_
  change rowMultiplier (fun n => multiply (a n) (b n)) p = rowMultiplier a p * rowMultiplier b p
  simp only [rowMultiplier,← map_mul,diagonal_mul_diagonal,wave_multiply,Complex.ofReal_mul]

set_option maxHeartbeats 800000 in
theorem op_self (V : Ultrafilter Index) (a : ℕ → Reading) : IsSelfAdjoint (op V a) := by
  refine (Ultra.operator_adjoint (A := multiplier a) (B := multiplier a) V ?_).symm
  refine .of_forall fun p => ?_
  change rowMultiplier a p = star (rowMultiplier a p)
  simp only [rowMultiplier,← map_star,star_eq_conjTranspose,diagonal_conjTranspose]
  congr 2
  funext i
  simp

def constant : Reading := ⟨∅,fun _ => 1,fun _ => (abs_one : |(1:ℝ)| = 1).le⟩

set_option maxHeartbeats 800000 in
theorem op_one (V : Ultrafilter Index) : op V (fun _ => constant) = 1 := by
  apply Ultra.operator_one
  refine .of_forall fun p => ?_
  change rowMultiplier (fun _ => constant) p = 1
  have he (x : UniqueCFT.Entropy.Pattern (Patch.total p)) : constant.wave p x = 1 := by
    rw [Reading.wave,dite_eq_left (show constant.s ⊆ Patch.total p from Finset.empty_subset _)]
    rfl
  simp only [rowMultiplier,he,Complex.ofReal_one,diagonal_one,map_one]

end Magnetic

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply
end
