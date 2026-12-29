module

public import UniqueCFT.Entropy.Loop.TorqueEqual
public import UniqueCFT.Entropy.Loop.TorqueBracket
public import UniqueCFT.Entropy.Strip.Rate
import Mathlib.Tactic.Linarith

/-! The increment at the end of a clipped strip controls the
one-sided pressure on its front. We translate the entire front by
one lattice unit. The opposite end then moves on a full rectangle. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Variation.Wedge

open MeasureTheory Real Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.Sweep.TwoSided UniqueCFT.Entropy.Sweep.Flux

def face (R L : ℝ) (f : ℝ → ℝ) := {z : ℂ | |z.im| < R ∧ f z.im < z.re ∧ z.re < L}

def read (S : Finset Sweep.Site → ℝ) (R L : ℝ) (f : ℝ → ℝ) (y : ℝ) :=
  inside S (face R L f) (Complex.mk (f y) y)

variable {S : Finset Sweep.Site → ℝ} {M R L : ℝ} {f : ℝ → ℝ}

theorem measurable_face (hf : Measurable f) (R L : ℝ) : MeasurableSet (face R L f) :=
  (measurable_window R).inter ((measurable_chart hf).inter
    (measurableSet_lt Complex.measurable_re measurable_const))

theorem window_face (hf : Measurable f) (h : ∀ y, |y| < R → |f y| < R) (L : ℝ) :
    Sweep.Window (face R L f) := by
  refine ⟨measurable_face hf R L, (window_strip R (-R) L).bounded.subset ?_⟩
  exact fun _ hz => ⟨hz.1, (abs_lt.mp (h _ hz.1)).1.trans hz.2.1, hz.2.2⟩

theorem measurable_read (S : Finset Sweep.Site → ℝ) (hf : Measurable f) (R L : ℝ) :
    Measurable (read S R L f) :=
  measurable_inside S (K := fun _ => face R L f) (measurable_snd (measurable_face hf R L))
    (Complex.measurableEquivRealProd.symm.measurable.comp (hf.prodMk measurable_id'))

theorem integrable_read (hm : SiteBound S M) (hf : Measurable f) (R L a b : ℝ) :
    IntegrableOn (read S R L f) (Ioo a b) :=
  Integrable.of_bound (measurable_read S hf R L).aestronglyMeasurable M
    (.of_forall fun _ => by rw [Real.norm_eq_abs]; exact inside_bound hm _ _)

theorem increment (hs : StripEntropy S M) (hf : Measurable f)
    (h : ∀ y, |y| < R → |f y| < R) (hr : 1 ≤ R) :
    average S (face R (6*R+1) f) - average S (face R (6*R) f) ≤
      stripCost S (2*R) (5*R+1) - stripCost S (2*R) (5*R) := by
  have hi : face R (6*R) f ∩ Sweep.strip R R (6*R+1) = Sweep.strip R R (6*R) := by
    ext z
    exact ⟨fun hz => ⟨hz.1.1, hz.2.2.1, hz.1.2.2⟩, fun hz =>
      ⟨⟨hz.1, (abs_lt.mp (h _ hz.1)).2.trans hz.2.1, hz.2.2⟩,
        hz.1, hz.2.1, hz.2.2.trans (lt_add_one _)⟩⟩
  have hu : face R (6*R) f ∪ Sweep.strip R R (6*R+1) = face R (6*R+1) f := by
    ext z
    constructor
    · rintro (hz | hz)
      · exact ⟨hz.1, hz.2.1, hz.2.2.trans (lt_add_one _)⟩
      exact ⟨hz.1, (abs_lt.mp (h _ hz.1)).2.trans hz.2.1, hz.2.2⟩
    intro hz
    rcases lt_or_ge z.re (6*R) with hx | hx
    · exact .inl ⟨hz.1, hz.2.1, hx⟩
    exact .inr ⟨hz.1, by linarith only [hr, hx], hz.2.2⟩
  have hv := average_submodular hs.submod (window_face hf h (6*R))
    (window_strip R R (6*R+1))
  rw [hi, hu, Flux.average_strip hs.translate, Flux.average_strip hs.translate,
    show 6*R - R = 5*R by ring, show 6*R+1 - R = 5*R+1 by ring] at hv
  linarith only [hv]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Variation.Wedge
end
