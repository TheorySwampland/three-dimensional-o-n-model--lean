module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Entry.Threshold
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Adjust.Singleton
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.Parcel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Choose one lower depth for geometry, all admissible singleton words, and the thin parcels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Adjust

open Filter Finset Real WordJet PowerSeries
open scoped Classical Topology



open Critical MeasureTheory NonGaussian Reference Recovery.Letter
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Mixing (mean)
open Network
open Network.Flow.Mark (Book)
open Contact (Words marks)
open Magnetic.Word.Geometry (Ready Allowed Margin)
open Meet.Weight (threshold actual start)
variable {κ : Type} {F : Flow.Frame κ} {b : Book κ}
    {A : Type} [Fintype A] {m g N B : ℕ} {K : Channel (width m) A}
    {R ρ : Spacing} {α : ℝ}

structure Geometry (F : Flow.Frame κ) (b : Book κ) (m g N B : ℕ)
    (R ρ : Spacing) (α : ℝ) : Prop where
  width_eq : F.period = (width m:ℝ)
  ratio : F.ratio.val = (B:ℝ)
  protect : 32 ≤ F.protect
  large : F.protect^2 < (B:ℝ)
  level : 1 ≤ N
  short : b.unit.val ≤ 1
  room : 64 ≤ R.val * F.protect
  small : R.val ≤ 1/4
  inner : b.hi ≤ R.val/16
  sensor : 64*ρ.val ≤ R.val
  margin : Margin α b.inner b.outer
  spread : 2*ρ.val ≤ α
  gap : 128 ≤ (g:ℝ)*ρ.val
  index : 8 ≤ g

theorem Geometry.depth [Fintype κ] (h : Geometry F b m g N B R ρ α)
    (hi : Meet.Mixing.Interior K) :
    ∃ C ≥ (1:ℝ), ∀ t : F.Tone, ∀ j ≥ Meet.Weight.start C (F.size t),
      Entry.Context K N R ρ b t j α ∧
      (∀ w : Words t, Ready α t j w → Contact.Parcel m g 0 j K (marks b t j w)) ∧
      ∀ u, Allowed u → Ready α t j {u} := by
  obtain ⟨c,hc,h₁⟩ := Entry.threshold h.level h.width_eq hi h.short h.protect
    (h.ratio.symm ▸ h.large) h.room h.small h.inner h.sensor h.margin h.spread
  have ha : 0 ≤ α := (mul_nonneg zero_le_two ρ.property.le).trans h.spread
  have hh := mul_le_mul_of_nonneg_left h.spread (Nat.cast_nonneg (α := ℝ) g)
  have hg : 0 < g := lt_of_lt_of_le (by decide) h.index
  obtain ⟨d,_,h₂⟩ := Contact.parcels F h.width_eq hi h.short ha hg
    (by linarith only [hh,h.gap] : 16 ≤ (g:ℝ)*α) 0
  obtain ⟨e,_,h₃⟩ := Magnetic.Word.Geometry.third F
  refine ⟨max c (max d e),hc.trans (le_max_left ..),fun t j hj => ?_⟩
  have hs := h₁ t j ((Layer.later (F.size_nonneg t) (le_max_left ..)).trans hj)
  have ht := (Layer.later (F.size_nonneg t) (le_max_right ..)).trans hj
  exact ⟨hs,h₂ t j ((Layer.later (F.size_nonneg t) (le_max_left ..)).trans ht),
    fun u hu => singleton hu hs.positive
      (h₃ t j ((Layer.later (F.size_nonneg t) (le_max_right ..)).trans ht) u hu)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Adjust
end
