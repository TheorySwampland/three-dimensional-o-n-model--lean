module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Delivery.Finish
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Choose the cost of the closed factors before selecting the radius of a coefficient test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet

open Filter Finset Real WordJet PowerSeries Network Critical MeasureTheory
open Network.Flow.Mark (Book)
open scoped Classical Topology

variable {κ : Type} [Fintype κ] [DecidableEq κ] {b : Book κ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {D A₀ C₀ q η V : ℝ}
    {a : Arm.Rate} {u : Setting ν b D A₀ C₀ q a}
    {F : Flow.Frame κ} {t : F.Tone} {k j : ℕ}
    {K₁ K₂ M c H α β ε : ℝ}

set_option maxHeartbeats 1000000 in
theorem Setting.small_at (u : Setting ν b D A₀ C₀ q a)
    (h₁ : 1 ≤ K₁) (h₂ : 1 ≤ K₂) (hc : 0 < c) (k : ℕ)
    (hβ : 0 < β) (hM : 1 ≤ M) :
    ∀ᶠ j : ℕ in atTop, ∀ {t : F.Tone} {ε : ℝ} {v : Contact.Realization b t}
      {p : Contact.Words t → Direction},
      Space b t u.l j ε →
      Contact.Initial b t ε j v p K₁ (exp (-c*j)) →
      Contact.Controlled t ε j k p K₂ (M*exp (Contact.fraction k (β/2)*j)) →
      Small b t u.l j k u.H (Arm.test β k j) (max K₁ K₂) ε u.δ v p := by
  let A := Cut.Wall.feeAt κ u.l u.H (max K₁ K₂)
  have hK : 1 ≤ max K₁ K₂ := h₁.trans (le_max_left ..)
  have hA : 1 ≤ A := Cut.Wall.fee_ge_one u.l u.H hK
  have hd := u.tuning.room.1
  filter_upwards [radius_small k hβ hd hA hM,Contact.close_room hc A,
    Contact.close_room hc (2*A/(u.δ/2))] with j hj hs ht t ε v p hspace hi ho
  obtain ⟨hm,hr,hR⟩ := hj
  refine ⟨hspace,u.budget _,hK,hd.le,by linarith only [u.tuning.room.2],
    (exp_pos _).le,exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (by positivity)) (Nat.cast_nonneg _)),_,_,(exp_pos _).le,hm,
    hi.mono h₁ (le_max_left ..) (exp_pos _).le,ho.mono h₂ (le_max_right ..) hm le_rfl,
    hs,?_,hr,hR⟩
  rw [← mul_div_assoc,div_le_iff₀ (half_pos hd),one_mul] at ht
  exact le_trans (le_of_eq (by change 2*exp (-c*j)*A = _; ring)) ht

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {X : Type} {s : ℕ} {x : X}
    {p : ℕ → ℕ → List Signal.Mark → X → Direction}

set_option maxHeartbeats 1300000 in
theorem Sheet.approximate (hβ : 0 < β) (hb : β ≤ α) (hc : β ≤ c)
    (z : Sheet A u t j k (Arm.test β k j) V η (loss H (2*c) (F.size t) j))
    (hz : z.p = Contact.probe b p s j t x) :
    Approximation F a u.L u.G u.ε k j t α (loss H c (F.size t) j)
      (Short.read b.unit b.base b.left b.right p s j t x) := by
  obtain ⟨v,hv,w,y,hh⟩ := z.charges
  rw [hz,← Contact.fill_eq] at hv
  exact near hβ hb hc hv w y hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
