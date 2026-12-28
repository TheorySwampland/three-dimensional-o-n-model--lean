module

import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Factorization
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Positive

/-! The likelihood ratio of the next wall is normalized even after
refreshing the true terminal. The two posterior wall densities are
evaluated at the same answers of every old channel. -/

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

/-- The wall information density for the history including every
current exact, Gaussian and magnetic reading. -/
def gain (ν : Channel.State) (X : ℝ) (U L P Z : Finset Site) (D : Finset White.Tag)
    (A : Finset Tag) :=
  Magnetic.logChange ν X U (Magnetic.old (truth P)) (Magnetic.labels (White.labels L D) A)
    (Magnetic.old (truth Z))

theorem gain_measurable (ν : Channel.State) (X : ℝ) (U L P Z : Finset Site)
    (D : Finset White.Tag) (A : Finset Tag) : Measurable (gain ν X U L P Z D A) :=
  Magnetic.change_measurable ..

theorem gain_integrable (ν : Channel.State) (X : ℝ) (U L P Z : Finset Site)
    (D : Finset White.Tag) (A : Finset Tag) :
    Integrable (gain ν X U L P Z D A) (Magnetic.law ν X A) :=
  Magnetic.change_integrable ..

namespace History

variable (h : History ν U L Z D A) (h' : History ν U (L ∪ P) Z D A)
include h h'

theorem gain_on (X : ℝ) : On (L ∪ P ∪ Z) D A (gain ν X U L P Z D A) := by
  have hs : P ⊆ U := subset_union_right.trans h'.inside
  have hg := Magnetic.change_uses ν X (Magnetic.inside_truth.mpr hs)
    (Magnetic.inside_record h.inside h.white h.trial)
    (Magnetic.inside_truth.mpr (h.next.trans sdiff_subset))
  rw [Magnetic.truth_record, union_comm, Magnetic.truth_record] at hg
  exact Magnetic.on_iff.mpr hg

theorem gain_fill (X : ℝ) (p : Sample) (z : Pattern 2 Z) :
    gain ν X U L P Z D A (fill Z (p,z)) =
      Real.log ((h'.prior X p).d z / (h.prior X p).d z) := by
  rw [gain, Magnetic.logChange, Magnetic.truth_record,
    Magnetic.conditional_fill ν X h.white h.trial h'.fixed,
    Magnetic.conditional_fill ν X h.white h.trial h.fixed]
  rfl

theorem gain_replace (hlp : Disjoint P L) (X : ℝ) (p : Sample)
    (y : Pattern 2 P) (z : Pattern 2 Z) :
    Real.exp (gain ν X U L P Z D A (fill P (fill Z (p,z),y))) * (h.prior X p).d z =
      (h'.prior X (fill P (p,y))).d z := by
  have hp : Disjoint P Z := (h'.fixed.mono_right subset_union_right).symm
  have hl := h.prior_on X z (fill P (p,y)) p
    (fill_same hlp p y) (fun _ _ => rfl) (fun _ _ => rfl)
  dsimp only at hl
  rw [Magnetic.fill_comm p hp.symm, h.gain_fill h', hl,
    Real.exp_log (div_pos ((h'.prior ..).pos _) ((h.prior ..).pos _)),
    div_mul_cancel₀ _ ((h.prior ..).pos _).ne']

theorem gain_normalized (hj : J ⊆ L) (hp : Disjoint P L) (X : ℝ) (y : Pattern 2 P) :
    (∫⁻ p, ENNReal.ofReal (Real.exp (gain ν X U L P Z D A (fill P (p,y)))) *
        ENNReal.ofReal (initial ν J P (fill P (p,y))) ∂Magnetic.law ν X A) =
      ∫⁻ p, ENNReal.ofReal (initial ν J P (fill P (p,y))) ∂Magnetic.law ν X A := by
  have hy : Measurable (fun p => fill P (p,y)) :=
    (Magnetic.measurable_fill P).comp measurable_prodMk_right
  refine h.normalized X (((gain_measurable ..).comp hy).exp.ennreal_ofReal.mul
    ((initial_measurable ..).comp hy).ennreal_ofReal) ?_
    (fun p => h'.prior X (fill P (p,y))) ?_
  · intro p q hs hn hm
    have hh : ∀ i ∈ L ∪ P ∪ Z, (fill P (p,y)).1.1 i = (fill P (q,y)).1.1 i := by
      rw [show L ∪ P ∪ Z = L ∪ Z ∪ P by ac_rfl]
      exact fill_union hs y
    exact congrArg₂ (· * ·)
      (congrArg (fun v => ENNReal.ofReal (Real.exp v)) (h.gain_on h' X _ _ hh hn hm))
      (congrArg ENNReal.ofReal (initial_fill_eq ν (p := p) (q := q)
        (fun i hi => hs i (mem_union_left _ (hj hi))) y))
  · intro p z
    have he := initial_fill_eq ν (p := fill Z (p,z)) (q := p)
      (fill_same (h.fixed.mono_right hj) p z) y
    simp only [Pi.mul_apply, Function.comp_apply]
    rw [he, mul_comm (ENNReal.ofReal (Real.exp _)), mul_assoc,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, h.gain_replace h' hp]

end History

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute
end
