module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Change
public import ONModel3D.StatisticalMechanics.LayerBridge.Surface.Region

/-! A single local wall comparison in a resampled region. The
likelihood ratio of the next wall and the original information density
are linked by a normalized exponential moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute

open MeasureTheory StatisticalMechanics Finset
open NonGaussian (betaChi)
open Critical
open Stress.Fixed.Construction.Displacement.Report
open Magnetic (Sample Tag On fill)
open LayerBridge.Exterior (read)
open scoped ENNReal

variable {ν : Channel.State} {J W P Z U L : Finset Site} {D : Finset White.Tag}
    {A : Finset Tag} {X : ℝ}

open LayerBridge.Surface (InRegion)

/-- In one replacement, J contains the original pins, L the current
true history, P the terminal, W all local private sources and Z the
outer wall. U may also contain other spins. -/
structure Setting (ν : Channel.State) (U J P W L Z : Finset Site)
    (D : Finset White.Tag) (A : Finset Tag) : Prop where
  region : InRegion betaChi U ν
  room : J ∪ W ∪ P ⊆ U
  old : J ⊆ L
  inside : L ∪ Z ⊆ J ∪ W
  fresh : Disjoint Z L
  terminal : Disjoint P (J ∪ W)
  white : ∀ i ∈ D, i.1 ∈ J ∪ W
  trial : ∀ j ∈ A, j.2.1 ⊆ J ∪ W

namespace Setting

variable (s : Setting ν U J P W L Z D A)
include s

theorem source : J ∪ W ⊆ U := subset_union_left.trans s.room

theorem history : L ⊆ U := subset_union_left.trans (s.inside.trans s.source)

theorem target : P ⊆ U := subset_union_right.trans s.room

theorem before : History ν U L Z D A where
  window := (s.region U (Subset.refl _)).window
  inside := s.history
  next := subset_sdiff.mpr ⟨subset_union_right.trans (s.inside.trans s.source), s.fresh⟩
  white _ hi := s.source (s.white _ hi)
  trial _ hj := (s.trial _ hj).trans s.source

theorem after : History ν U (L ∪ P) Z D A where
  window := s.before.window
  inside := union_subset s.history s.target
  next := subset_sdiff.mpr ⟨subset_union_right.trans (s.inside.trans s.source),
    disjoint_union_right.mpr ⟨s.fresh, s.terminal.symm.mono_left
      (subset_union_right.trans s.inside)⟩⟩
  white := s.before.white
  trial := s.before.trial

/-- Exponential moment one of the excess log density. The raw
conditional information density is evaluated on the same sample,
even when the exceptional event also reads noisy channels. -/
theorem exponential (X : ℝ) :
    (∫⁻ p, ENNReal.ofReal (Real.exp (gain ν X U L P Z D A p - increment ν J P W p.1.1))
      ∂Magnetic.law ν X A) = 1 := by
  have hi : On (J ∪ W ∪ P) D A (fun p =>
      ENNReal.ofReal (Real.exp (gain ν X U L P Z D A p))) := by
    intro p q ht hn hm
    have h : L ∪ P ∪ Z ⊆ J ∪ W ∪ P := by
      rw [show L ∪ P ∪ Z = L ∪ Z ∪ P by ac_rfl]
      exact union_subset_union s.inside (Subset.refl _)
    exact congrArg (fun v => ENNReal.ofReal (Real.exp v))
      (s.before.gain_on s.after X p q (fun i hi => ht _ (h hi)) hn hm)
  have hj : J ⊆ U := subset_union_left.trans s.source
  have hw : J ∪ P ⊆ U := union_subset hj s.target
  have h₁ := (s.region _ s.room).window
  have h₂ := (s.region _ s.source).window
  simp only [sub_eq_add_neg, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
  rw [redraw h₁ h₂ s.white s.trial s.terminal X
    (gain_measurable ..).exp.ennreal_ofReal hi]
  apply Eq.trans _ (initial_mass (s.region _ hw).window (s.region _ hj).window
    (s.terminal.mono_right subset_union_left) X A)
  exact lintegral_congr (s.before.gain_normalized s.after s.old
    (s.terminal.mono_right (subset_union_left.trans s.inside)) X)

end Setting

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute
end
