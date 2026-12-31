module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder.Data
import Mathlib.Tactic.Positivity

/-! Uniform temporal prices and the simultaneous field and law
coefficients at each integer offset. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder

open Filter Finset MeasureTheory Reference Critical
open Meet.Reading (Hilbert positive)
open Meet.Reading.Orbit
open LocalTest (regular)
open Chain.Scale.Report.Gain.Carrier (Decays canon)
open Chain.Scale.Report.Gain.Carrier.Contact (Words Follows model_positive)
open Letter.Packet.Field (Model)
open scoped Classical Topology RealInnerProductSpace

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ} {v : Model Q Δ m A}
    {D : Detector A X} {x : X} {U : Ultrafilter ℕ}


structure Profile (w : Data v D x U) where
  h : ℕ → ℤ → Axis.State v
  g : ℕ → ℤ → Module.Dual ℝ (regular v.fixed)
  field : ∀ n j, Follows U (w.base j) v.q (w.vec n j) (h n j).val.val
  law : ∀ n j, Realizes U (w.row n j) (g n j)
  price : ∀ n, Axis.Priced v (g n)

variable {w : Data v D x U}

theorem Data.profile (w : Data v D x U) : Nonempty (Profile w) := by
  have hh (n : ℕ) (j : ℤ) :
      ∃ y : Axis.State v, Follows U (w.base j) v.q (w.vec n j) y.val.val := by
    refine state v (w.words j) (w.prob j).positive ?_ ?_ ?_
    · filter_upwards [w.axis.centered n,inside w.time j] with s hs hi
      exact hs _ hi.room.le
    · filter_upwards [w.axis.symmetric n,inside w.time j] with s hs hi
      exact hs _ hi.room.le
    · intro k hk
      obtain ⟨d,hd,h⟩ := w.forward n k hk
      obtain ⟨C,_,hC⟩ := h 1 one_pos
      exact ⟨d,hd,_,hC j⟩
  have hg (n : ℕ) : ∃ g : ℤ → Module.Dual ℝ (regular v.fixed),
      (∀ j, Realizes U (w.row n j) (g j)) ∧ Axis.Priced v g := by
    obtain ⟨k,a,hk,h⟩ := w.backward n
    obtain ⟨B,_,hB⟩ := h 1 one_pos
    choose g h₁ h₂ using fun j => functional v.fixed w.panel (w.prob j) hk (hB j)
    refine ⟨g,h₁,a,k,hk,?_⟩
    intro γ hγ
    obtain ⟨C,hC,hb⟩ := h γ hγ
    exact ⟨C,hC,fun j => h₂ j _ (hb j)⟩
  choose h hf using hh
  choose g hl hp using hg
  exact ⟨⟨h,g,hf,hl,hp⟩⟩

theorem Profile.bound (z : Profile w) (n : ℕ) : Axis.Bounded v (z.h n) := by
  intro a k hk γ hγ
  obtain ⟨d,hd,h⟩ := w.forward n k hk
  obtain ⟨C,hC,hb⟩ := h γ hγ
  obtain ⟨B,hB,hsize⟩ := budget v (half_pos hd) a
  have hf := Source.factor_pos hd
  refine ⟨B*(Source.factor d*C),by positivity,fun j => ?_⟩
  rw [mul_assoc,mul_assoc]
  exact hsize hk (state_size v (w.words j) (w.prob j).positive (x := z.h n j)
    (z.field n j) hk hd (hb j))

theorem Profile.decays (z : Profile w) (n : ℕ) (j : ℤ) (k : ℕ) (hk : 2 ≤ k) :
    ∃ d > (0:ℝ), ∃ C > (0:ℝ), Decays v.q k d C
      (canon (model_positive v) (z.h n j).val.val) := by
  obtain ⟨d,hd,h⟩ := w.forward n k hk
  obtain ⟨C,hC,hb⟩ := h 1 one_pos
  have hf := Source.factor_pos hd
  have hg : 0 < Axis.growth 1 j := Real.exp_pos _
  exact ⟨d/2,half_pos hd,_,mul_pos hf (mul_pos hC hg),
    state_size v (w.words j) (w.prob j).positive (x := z.h n j) (z.field n j) hk hd (hb j)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Cylinder
end
