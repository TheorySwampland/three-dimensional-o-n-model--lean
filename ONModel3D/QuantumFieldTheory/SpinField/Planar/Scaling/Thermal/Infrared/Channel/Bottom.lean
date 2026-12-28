module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Channel.Resolution

/-! The exact singlet cutoff of the antipodal family. It is defined
without choosing a spectral measure, and itself obeys the strict crossing margin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Channel

open Critical
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Foundation Filter MeasureTheory Stress Stress.Geometry
open Stress.Insertion Stress.Insertion.Radial
open Dose.Leg (Magnetic)
open Dose.Neutral.Dipole (unitAxis axis_unit point_unit position position_radius
  antipodal vacuum order doublet shot)
open Crossing.Mobius (frame point point_injective Interior)
open Trigonometric (Equivariant)
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Δ t s e : ℝ} {x : Point 2} {z : ℂ} {P : FieldLaw 2}
    {S : LatticeFamily}

def bottom (K : Kernel 2) (Δ : ℝ) := sSup {e : ℝ | Floor K Δ e}

theorem Floor.mono {b : ℝ} (he : Floor K Δ e) (hb : b ≤ e) : Floor K Δ b :=
  fun t ht hu p hp => he t ht hu p (hp.trans_le hb)

theorem Floor.sup (he : Floor K Δ e) : Floor K Δ (bottom K Δ) := by
  intro t ht hu p hp
  obtain ⟨a,ha,hpa⟩ := exists_lt_of_lt_csSup
    (show {d : ℝ | Floor K Δ d}.Nonempty from ⟨e,he⟩) hp
  exact ha t ht hu p hpa

variable (hS : IsRawField S) (hP : P ∈ Reheat.family S) (ht : Scales P Δ)
    (hl : 1/2 < Δ) (hu : Δ ≤ 3/4) (hc : Conformal (Reheat.componentKernel P) Δ)

include hS hP ht hl hu hc

theorem le_bottom (he : Floor (Reheat.componentKernel P) Δ e) :
    e ≤ bottom (Reheat.componentKernel P) Δ := by
  refine le_csSup ⟨min (4*Δ) (11/4),fun d hd => ?_⟩ he
  have hh := margin hS hP ht hc hl hu hd
  linarith only [hh]

theorem bounds :
    2*Δ ≤ bottom (Reheat.componentKernel P) Δ ∧
      bottom (Reheat.componentKernel P) Δ + 1/1000 < min (4*Δ) (11/4) := by
  have he := automatic hS hP ht hl.le hc
  exact ⟨le_bottom hS hP ht hl hu hc he,margin hS hP ht hc hl hu he.sup⟩

theorem sees (he : bottom (Reheat.componentKernel P) Δ < e) :
    ∃ t ∈ Set.Ioo (0:ℝ) 1, ∃ p < e, shot (Reheat.componentKernel P) Δ t unitAxis ∉
      (Radial.Band (magneticExtension (Reheat.componentKernel P)) Δ p)ᗮ := by
  by_contra! hn
  exact he.not_ge (le_bottom hS hP ht hl hu hc fun t h₁ h₂ => hn t ⟨h₁,h₂⟩)

omit hu in
theorem exact_resolution :
    let K := Reheat.componentKernel P
    ∃ μ : Crossing.Spectrum, Crossing.Resolution (K 4) Δ μ ∧
      Crossing.Spectrum.SpinBound μ ∧ ∀ᵐ x ∂μ .singlet, bottom K Δ ≤ x.1 :=
  resolution hS hP ht hl.le hc (automatic hS hP ht hl.le hc).sup

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Channel
end
