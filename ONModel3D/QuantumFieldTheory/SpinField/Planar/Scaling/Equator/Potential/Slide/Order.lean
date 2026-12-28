module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Work
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Aperture
import Mathlib.MeasureTheory.Group.Prod

/-! A pointwise ordered representative from angle-dependent
a.e. diagonal identities, with unchanged integral estimates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter MeasureTheory Set
open scoped Topology

namespace Slide

/-- Choose the radial representative by the diagonal equal-sign force
at every angle. The original identity can have different null sets at
different angles. -/
def ordered (D : ℝ → ℝ) (Φ : ℝ → ℝ → ℝ) (u t : ℝ) :=
  D t - 2 * Real.exp t * Φ u t

structure DiagonalLaw (D : ℝ → ℝ) (Φ g : ℝ → ℝ → ℝ) (B : ℝ) : Prop where
  monotone : ∀ t, MonotoneOn (fun u => Φ u t) (Ioc 0 B)
  identity : ∀ u ∈ Ioc 0 B, g u =ᵐ[volume] ordered D Φ u

variable {D : ℝ → ℝ} {Φ g : ℝ → ℝ → ℝ} {B u : ℝ} {b : ℕ → ℝ}

namespace DiagonalLaw

theorem order (h : DiagonalLaw D Φ g B) (t : ℝ) :
    AntitoneOn (fun u => ordered D Φ u t) (Ioc 0 B) := by
  intro i hi j hj hij
  exact sub_le_sub le_rfl (mul_le_mul_of_nonneg_left (h.monotone t hi hj hij)
    (mul_nonneg zero_le_two (Real.exp_pos t).le))

theorem shift (h : DiagonalLaw D Φ g B) (hu : u ∈ Ioc 0 B) (t : ℝ) :
    (fun s => g u (t + s)) =ᵐ[volume] (fun s => ordered D Φ u (t + s)) :=
  (measurePreserving_add_left (volume : Measure ℝ) t).quasiMeasurePreserving.ae (h.identity u hu)

theorem integral (h : DiagonalLaw D Φ g B) (hu : u ∈ Ioc 0 B) (t a c : ℝ) :
    (∫ s in a..c, g u (t + s)) = ∫ s in a..c, ordered D Φ u (t + s) :=
  intervalIntegral.integral_congr_ae_restrict (ae_restrict_of_ae (h.shift hu t))

theorem variation {M W : ℕ → ℝ → ℝ → ℝ} (h : DiagonalLaw D Φ g B)
    (hb : Aperture b B) (hv : Variation M (g ∘ b) W) :
    Variation M (ordered D Φ ∘ b) W where
  symm := hv.symm
  integrable k t a c := (intervalIntegrable_congr_ae
    (ae_restrict_of_ae (h.shift (hb.valid k) t))).mp (hv.integrable _ _ _ _)
  change := by
    intro k t x y
    have he := hv.change k t x y
    simp only [Function.comp_apply] at he ⊢
    rw [← h.integral (hb.valid k)]
    exact he

theorem first (h : DiagonalLaw D Φ g B) (hb : Aperture b B) (hf : First (g ∘ b)) :
    First (ordered D Φ ∘ b) := by
  intro L hL
  obtain ⟨C, hc⟩ := hf L hL
  refine ⟨C, ?_⟩
  filter_upwards [hc] with t ht
  have he : retreat (ordered D Φ ∘ b) L t = retreat (g ∘ b) L t := by
    refine intervalIntegral.integral_congr_ae_restrict (ae_restrict_of_ae ?_)
    filter_upwards [h.shift (hb.valid 0) t] with s hs
    simp only [Function.comp_apply, hs]
  exact he.trans_le ht

theorem adjacent {M W : ℕ → ℝ → ℝ → ℝ} (h : DiagonalLaw D Φ g B)
    (hb : Aperture b B) (hs : Work.Adjacent M (g ∘ b) W) :
    Work.Adjacent M (ordered D Φ ∘ b) W := by
  intro a t j
  have he (k : ℕ) : Work.radial (ordered D Φ ∘ b) a t k = Work.radial (g ∘ b) a t k := by
    simpa only [Work.radial, Function.comp_apply] using
      congrArg (fun r => Real.pi / 2 * r) (h.integral (hb.valid k) t (-(a : ℝ)) a).symm
  rw [he, he]
  exact hs _ _ _

end DiagonalLaw

end Slide

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
