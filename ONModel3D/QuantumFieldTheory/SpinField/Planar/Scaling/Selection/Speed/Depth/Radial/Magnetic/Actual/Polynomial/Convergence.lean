module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Polynomial.Forward
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet.Series

/-! Summability witnesses on the true finite interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Polynomial

open Filter Finset Reference
open Meet.Green (discount discount_pos discount_near)
open Meet.Reading (positive Hilbert)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter.Restart.Symmetry (Group3)
open Chain.Scale.Report.Gain.Carrier (Decays advance)
open Chain.Scale.Report.Gain.Carrier.Tier (Symmetric Respects zero_decays)
open Chain.Scale.Report.Gain.Carrier.Spin (Admissible)
open Chain.Scale.Report.Gain.Carrier.Feedback (summed)
open Word.Arm (Sampling)
open Jet (Fields Laws Solvers)
open Real (exp)
open scoped Classical RealInnerProductSpace

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {s m N n k j p t : ℕ}
    {K : Channel (width m) A} {κ γ d r B e C₁ C₂ C₃ : ℝ}
    {β : Group3 →* Equiv.Perm A} {hc : Meet.Mixing.Interior K} {hκ : 0 < κ}
    {D : Detector A X} {hN : D.sites ⊆ box N} {u : ∀ n, Sampling X (n+1)}
    {q : ℕ → ℕ → Letters A} {hq : ∀ s i, Lower (q s i) κ} {hh : ∀ s i, Homogeneous (q s i)}
    {l : Filter ℕ} {R S : ℕ → ℕ} {hs : ∀ s, N ≤ S s}
    {Y : Fields X q} {F : Laws A X S} {w : Solvers q S X}

namespace Series

variable (h : Jet.Series l R β hc hκ hq hh D hN hs u w r Y F)

include h

theorem field_converges (n : ℕ) :
    ∀ᶠ s in l, ∀ x, ‖x‖ ≤ 1 → ∀ i ≤ 2*R s,
      Converges (q s i) (Jet.layers hκ (hq s) (Y s x) n i) (Y s x n i) := by
  obtain ⟨d,hd,hf⟩ := (h.stage n).forward h.built 2 le_rfl
  obtain ⟨C,_,hf⟩ := hf 1 one_pos _ (Jet.maximum_pos (u n))
  filter_upwards [hf] with s hf x hx i hi
  exact Converges.field (positive (hq s i) hκ) (hf x (Jet.factor_le _ _ hx) i hi) hd

theorem source_converges (n : ℕ) :
    ∀ᶠ s in l, ∀ x, ‖x‖ ≤ 1 → ∀ i < 2*R s,
      let H := (Jet.source hc hκ (hq s) (Y s x) (F s x) n i).1
      Converges (q s (i+1)) H (summed (q s (i+1)) H) := by
  obtain ⟨j,t,_,h⟩ := h.stage n
  obtain ⟨_,_,e,he,h⟩ := h 2 le_rfl
  obtain ⟨_,_,_,_,_,_,_,_,_,_,h⟩ := h 1 one_pos
  filter_upwards [h] with s hs x hx i hi
  obtain ⟨_,hs⟩ := hs
  exact Converges.layers he ((hs x hx).2 i hi)

end Series

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Polynomial
end
