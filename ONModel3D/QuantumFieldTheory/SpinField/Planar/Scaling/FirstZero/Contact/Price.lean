module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Contact.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Pencil.Price
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Side.Small

/-! One bound covers a finite list of fixed windows against any
unit-mass source. A vanishing remainder has a uniformly small price
against both the moving source and every member of the fixed list. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Contact

open Critical Collision Filter MeasureTheory
open scoped Topology

variable {μ : FieldLaw 2} {Δ : ℝ} {P N : List RealTest}

private theorem price_swap (μ : FieldLaw 2) (f g : RealTest) :
    Pencil.price μ f g = Pencil.price μ g f := by
  unfold Pencil.price
  rw [moment_swap μ [f] [g], Complex.norm_conj]

private theorem row_mass (hu : UnitCovariance μ Δ) (hd : 0 < Δ) (hd' : Δ < 3/2)
    (hn : Windows N) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : RealTest, Window f → Row μ f N (C * ∫ y, f y) := by
  induction N with
  | nil => exact ⟨1, zero_lt_one, by simp [Row]⟩
  | cons g N ih =>
    obtain ⟨C,hC,hb⟩ := Pencil.price_bound hu hd hd' (hn g List.mem_cons_self)
    obtain ⟨B,_,he⟩ := ih (fun x hx => hn x (List.mem_cons_of_mem g hx))
    refine ⟨max C B, hC.trans_le (le_max_left ..), fun f hf x hx => ?_⟩
    have hm : 0 ≤ ∫ y, f y := integral_nonneg hf.2
    rcases List.mem_cons.mp hx with rfl | hx
    · exact (hb f hf).trans (mul_le_mul_of_nonneg_right (le_max_left ..) hm)
    exact (he f hf x hx).trans (mul_le_mul_of_nonneg_right (le_max_right ..) hm)

theorem prices (hu : UnitCovariance μ Δ) (hd : 0 < Δ) (hd' : Δ < 3/2)
    (hp : Windows P) (hn : Windows N) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : RealTest, Window p → (∫ y, p y) = 1 →
      Bound μ (p::P) N C ∧ Bound μ P (p::N) C := by
  have hall : Windows (P ++ N) := fun f hf => (List.mem_append.mp hf).elim (hp f) (hn f)
  obtain ⟨C,hC,hb⟩ := row_mass hu hd hd' hall
  obtain ⟨B,hB⟩ := (P.finite_toSet.image (fun f => C * ∫ y, f y)).bddAbove
  have hfixed : Bound μ P N (max C B) := by
    intro f hf g hg
    exact (hb f (hp f hf) g (List.mem_append_right P hg)).trans
      ((hB (Set.mem_image_of_mem _ hf)).trans (le_max_right ..))
  refine ⟨max C B, hC.trans_le (le_max_left ..), fun p hw hm => ?_⟩
  have hrow := hb p hw
  rw [hm, mul_one] at hrow
  constructor
  · intro f hf g hg
    rcases List.mem_cons.mp hf with rfl | hf
    · exact (hrow g (List.mem_append_right P hg)).trans (le_max_left ..)
    exact hfixed f hf g hg
  · intro f hf g hg
    rcases List.mem_cons.mp hg with rfl | hg
    · rw [price_swap]
      exact (hrow f (List.mem_append_left N hf)).trans (le_max_left ..)
    exact hfixed f hf g hg

theorem low (hu : UnitCovariance μ Δ) (hd : 0 < Δ) (hd' : Δ < 3/2)
    {g : RealTest} (hg : Window g) {s : ℕ → RealTest} (hs : Remainder g s) (hn : Windows N)
    {a : ℝ} (ha : 0 < a) :
    ∀ᶠ n in atTop, ∀ p : RealTest, Window p → (∫ y, p y) = 1 → Row μ (s n) (p::N) a := by
  obtain ⟨C,_,hb⟩ := row_mass hu hd hd' hn
  have ht := hs.2.2.const_mul C
  rw [mul_zero] at ht
  filter_upwards [Side.small hu hd hd' hg hs.1 hs.2.1 hs.2.2 ha,
    ht.eventually_le_const ha] with n hsmall hmass p hp hp' f hf
  rcases List.mem_cons.mp hf with rfl | hf
  · rw [price_swap]
    exact hsmall _ hp hp'
  exact (hb _ (hs.1 n) f hf).trans hmass

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Contact
