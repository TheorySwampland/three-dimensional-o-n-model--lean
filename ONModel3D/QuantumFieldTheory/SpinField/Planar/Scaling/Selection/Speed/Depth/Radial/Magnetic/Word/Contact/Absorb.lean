module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.Allowance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.Sized

/-! The aperture threshold can be enlarged once before choosing
a coefficient order. Use the same threshold for both actual
matrix recovery and all coarse estimates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact

open Filter Real
open Cut.Program (gain gain_one gain_power)
open scoped Topology
variable {k j : ℕ} {A K M B ε c : ℝ}

open Network
open Meet.Weight (start)
variable {κ : Type} [Fintype κ] {F : Flow.Frame κ}

omit [Fintype κ] in
theorem enlarge {P : ℕ → Prop} (hp : ∀ᶠ j in atTop, P j)
    {C : ℝ} (hc : 1 ≤ C) :
    ∃ D ≥ C, ∀ t : F.Tone, ∀ j ≥ Meet.Weight.start D (F.size t), P j := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp hp
  refine ⟨max C m,le_max_left ..,fun t j hj => hm j (le_trans ?_ hj)⟩
  apply Nat.cast_le (α := ℝ) |>.mp
  have hs : 1 ≤ 1 + F.size t := le_add_of_nonneg_right (F.size_nonneg _)
  exact (le_max_right C (m:ℝ)).trans ((le_mul_of_one_le_right
    (zero_le_one.trans (hc.trans (le_max_left ..))) hs).trans (Nat.le_ceil _))

theorem close_room (hc : 0 < c) (A : ℝ) :
    ∀ᶠ j : ℕ in atTop, exp (-c*j) * A ≤ 1 := by
  have ht := tendsto_natCast_atTop_atTop.const_mul_atTop hc
  filter_upwards [(tendsto_exp_atTop.comp ht).eventually_ge_atTop A] with j hj
  rw [neg_mul,exp_neg,inv_mul_le_iff₀ (exp_pos _),mul_one]
  exact hj

theorem small_change (hc : 0 < c) (hu : 0 ≤ A) (hB : 0 ≤ B)
    (hk : A*B ≤ K) (hm : 0 ≤ M) (ht : M ≤ gain k j c) :
    A * M^2 * (exp (-(4*c)*j) * B) ≤ exp (-(2*c)*j) * K := by
  have hs : M ≤ exp (c*j) := ht.trans (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (div_le_self hc.le (by simp)) (Nat.cast_nonneg _)))
  have he : exp (c*j)^2 * exp (-(4*c)*j) = exp (-(2*c)*j) := by
    rw [sq,← exp_add,← exp_add]
    congr 1
    ring
  calc
    _ ≤ A * exp (c*j)^2 * (exp (-(4*c)*j) * B) := by gcongr
    _ = exp (-(2*c)*j) * (A*B) := by rw [← he]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hk (exp_pos _).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact
end
