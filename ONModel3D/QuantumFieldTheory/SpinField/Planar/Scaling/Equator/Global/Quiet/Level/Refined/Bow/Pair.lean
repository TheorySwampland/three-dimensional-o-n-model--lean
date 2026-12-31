module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Seen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Bow.Cost

/-! Compare increments for equal spherical chords on each latitude,
using the same pair of marks for the whole radial integral. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow

open Real Set Filter MeasureTheory
open Latitude (belt widths)
open Loop (patch)

abbrev Readout := ℝ × ℝ → Set ℂ → ℝ

def Same (f g : ℝ × ℝ → ℝ) :=
  ∀ θ ∈ belt, ∀ᵐ r : ℝ, r ∈ widths → f (θ,r) = g (θ,r)

theorem Bounds.replace {f g : ℝ × ℝ → ℝ} {a : ℝ} (h : Bounds a f)
    (he : Same g f) : Bounds a g := by
  refine h.mono fun θ ht => ?_
  filter_upwards [ae_restrict_of_ae (he θ ht),ae_restrict_mem (show MeasurableSet widths from
    measurableSet_Ioo)] with r h' hr
  rw [h' hr]

theorem Requires.equal_caps {d e : ℝ → ℝ} (hd : Allowed d) (he : Allowed e) (φ ψ : ℝ) :
    Requires fun t => ∀ F : Readout, Congruence.Law F t →
      Same (fun z => F z (Bow.cap z (d z.1) φ)) (fun z => F z (Bow.cap z (e z.1) ψ)) := by
  refine ((Requires.cap hd φ).and (Requires.cap he ψ)).mono fun _ h F hF θ ht => ?_
  filter_upwards [hF.cap (φ := φ) (φ' := ψ) ht (hd θ ht) (he θ ht)] with r hh hr
  exact hh hr (h.1 _ ⟨ht,hr⟩) (h.2 _ ⟨ht,hr⟩)

theorem Requires.equal_rises {d e : ℝ → ℝ} (hd : Allowed d) (he : Allowed e)
    {φ ψ α β : ℝ} (hc : ∀ θ ∈ belt,
      sin (d θ)*|sin ((φ-ψ)/2)| = sin (e θ)*|sin ((α-β)/2)|)
    (hl : ∀ θ ∈ belt, sin (d θ)*|sin ((φ-ψ)/2)| ≤ 1/100) :
    Requires fun t => ∀ F : Readout, Congruence.Law F t →
      Same (fun z => rise (F z) z (d z.1) φ ψ) (fun z => rise (F z) z (e z.1) α β) := by
  refine (((Requires.cap hd φ).and (Requires.cap he α)).and
    ((Requires.pair hd φ ψ).and (Requires.pair he α β))).mono fun _ h F hF θ ht => ?_
  filter_upwards [hF.rise ht (hd θ ht) (he θ ht) (hc θ ht) (hl θ ht)] with r hh hr
  have hz : (θ,r) ∈ patch := ⟨ht,hr⟩
  exact hh hr (h.1.1 _ hz) (h.1.2 _ hz) (h.2.1 _ hz) (h.2.2 _ hz)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Bow
end
