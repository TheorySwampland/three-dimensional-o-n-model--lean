module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Reverse.Section
import Mathlib.MeasureTheory.Group.Integral

/-! # The three parts of the extra polygon sweep

The two matched parts use the same measure after translation. The
middle rows are bounded separately and need no sign for the integrand. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Reverse

open Filter MeasureTheory Set Real Metric
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.Sweep.Inner UniqueCFT.Entropy.Sweep.Inner.Polygon
open UniqueCFT.Geometry.Polygon

def low (A : Set ℂ) (y : ℝ) := {z ∈ A | z.im < y}
def high (A : Set ℂ) (y : ℝ) := {z ∈ A | y ≤ z.im}

theorem low_measurable {A : Set ℂ} (h : MeasurableSet A) (y : ℝ) :
    MeasurableSet (low A y) :=
  h.inter (measurableSet_lt Complex.measurable_im measurable_const)

theorem high_measurable {A : Set ℂ} (h : MeasurableSet A) (y : ℝ) :
    MeasurableSet (high A y) :=
  h.inter (measurableSet_le measurable_const Complex.measurable_im)

private theorem rows {A : Set ℂ} {f : ℂ → ℝ} (hm : MeasurableSet A)
    (hi : IntegrableOn f A) (y : ℝ) :
    (∫ z in A, f z) = (∫ z in low A y, f z) + ∫ z in high A y, f z := by
  have hd : Disjoint (low A y) (high A y) := disjoint_left.mpr fun z hl hh => hl.2.not_ge hh.2
  have he : low A y ∪ high A y = A := by
    ext z
    constructor
    · exact fun h => h.elim (fun hx => hx.1) (fun hx => hx.1)
    intro hz
    rcases lt_or_ge z.im y with h | h
    · exact Or.inl ⟨hz,h⟩
    exact Or.inr ⟨hz,h⟩
  rw [← setIntegral_union hd (high_measurable hm y) (hi.mono_set (fun _ hz => hz.1))
    (hi.mono_set (fun _ hz => hz.1)),he]

namespace Slant

variable {A B : Set ℂ} {a : Circle} {x : ℂ} {h r : ℝ}
variable (p : Slant A B a x h r)

include p

theorem matched {f g : ℂ → ℝ}
    (hA : MeasurableSet (front A h)) (hB : MeasurableSet (front B h))
    (hf : IntegrableOn f (front A h)) (hg : IntegrableOn g (front B h))
    (ht : ∀ z, g z ≤ f z) (hb : ∀ z, g (z + h • (a:ℂ)) ≤ f z) :
    (∫ z in front B h, g z) ≤ (∫ z in front A h, f z) +
      ∫ z in high (low (front B h) x.im) (x.im + (h • (a:ℂ)).im), g z := by
  let d := h • (a:ℂ)
  let y := x.im + d.im
  have hy : y ≤ x.im := by
    unfold y d
    rw [tangent_im]
    exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos p.width.le p.down.le)
  have eq₁ : high (front B h) x.im = high (front A h) x.im := by
    ext z
    exact ⟨fun hz => ⟨(p.top hz.2).mp hz.1,hz.2⟩,fun hz => ⟨(p.top hz.2).mpr hz.1,hz.2⟩⟩
  have eq₂ : (fun z => z+d) ⁻¹' low (low (front B h) x.im) y = low (front A h) x.im := by
    ext z
    have hh : (z+d).im < y ↔ z.im < x.im := by simp [y]
    constructor
    · intro hz
      have h := hh.mp hz.2
      exact ⟨(p.bottom h.le).mp hz.1.1,h⟩
    intro hz
    exact ⟨⟨(p.bottom hz.2.le).mpr hz.1,(hh.mpr hz.2).trans_le hy⟩,hh.mpr hz.2⟩
  have lowB : IntegrableOn g (low (front B h) x.im) := hg.mono_set fun _ hz => hz.1
  have hp := (measurePreserving_add_right (volume : Measure ℂ) d).restrict_preimage
    (low_measurable (low_measurable hB x.im) y)
  rw [eq₂] at hp
  have e : (∫ z in low (low (front B h) x.im) y, g z) ≤
      ∫ z in low (front A h) x.im, f z := by
    rw [← hp.integral_comp (measurableEmbedding_addRight d) g]
    exact integral_mono (hp.integrable_comp_of_integrable (lowB.mono_set fun _ hz => hz.1))
      (hf.mono_set fun _ hz => hz.1) hb
  have hh : (∫ z in high (front B h) x.im, g z) ≤ ∫ z in high (front A h) x.im, f z := by
    have hg' : IntegrableOn g (high (front B h) x.im) := hg.mono_set fun _ hz => hz.1
    rw [eq₁] at hg' ⊢
    exact integral_mono hg' (hf.mono_set fun _ hz => hz.1) ht
  rw [rows hB hg x.im,rows hA hf x.im,rows (low_measurable hB x.im) lowB y,
    add_right_comm]
  exact add_le_add (add_le_add e hh) le_rfl

end Slant

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Reverse
end
