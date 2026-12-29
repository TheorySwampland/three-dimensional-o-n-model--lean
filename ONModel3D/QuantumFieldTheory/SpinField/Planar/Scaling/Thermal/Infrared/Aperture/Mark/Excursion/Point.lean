module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Excursion.Paid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Bounds
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Excursion.Point

/-! For any prescribed macroscopic excursion height, choose an inner
mesh once, then take the actual row and finally its free volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Excursion

open Filter
open scoped Topology InnerProductSpace

open NonGaussian Bridge
open StatisticalMechanics.PhaseDiagram
open Thermal.Length
open Record.Contact (Annulus region window)
open Threshold (axial)
open Qualification (amplitude)
open Current.Twist.Row.Aperture.Excursion (size coefficient coefficient_pos fit room)
open scoped ENNReal Classical

theorem point (h : Bounds) (V : Annulus) (l : ℕ) {v : ℝ} (hv : 0 < v) :
    ∃ (p : ℕ) (C : ℝ), 0 < C ∧ ∀ τ : Length.Band, ∀ j ≥ p, (2:ℝ)^j * m τ ≤ 1 →
      ∀ᶠ N in atTop, ∀ x ∈ region V j, ∀ y ∈ region V j, ∀ e ∈ window j,
        ∀ t : ℝ, t ≤ 2^(j-p) →
        (∑' f, ∑' w, ∑' r, entry τ V N j t (v*2^(j-l)) x y e f w r) ≤
          ENNReal.ofReal (C * axial (XY.freeState τ) (2^j) * amplitude (XY.freeState τ) (2^j)^2) := by
  let d := 4*(11+h.L+10)
  obtain ⟨p,hp⟩ := fit V d l hv
  obtain ⟨U,_,hu⟩ := h.triple p
  refine ⟨p,coefficient (32*d) h.L h.K (cost h.D p U) h.T,
    coefficient_pos ..,fun τ j hj hs => ?_⟩
  obtain ⟨h₁,h₂⟩ := hp j hj
  let i := j-p
  have hi := dyadic_mono (in_band τ.property) (Nat.sub_le j p) hs
  have he : Scale τ i j (cost h.D p U) :=
    scale τ (h.record τ j hs) (Nat.sub_add_cancel hj) (hu τ j hs hj)
  filter_upwards [h.hit τ i hi,h.roots τ τ.property i hi,room V j (16*(d*2^i))]
    with N h₃ h₄ h₅ x _ y hy e _ t h₆
  exact entry_bound τ (by norm_num : 10 ≤ (11:ℕ)) h.hK he (Nat.sub_le ..) h₃
    h.hL h.hT h₄ (size 11 h.L i) (h₅ y hy) V h₁ h₂ h₆ x e

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Excursion
end
