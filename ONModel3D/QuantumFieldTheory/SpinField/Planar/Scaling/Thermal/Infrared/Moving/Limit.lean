module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Removal.Tail

/-! Every fixed exterior magnetic word has its full unclipped limit
along the common subsequence of bounded observations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving

open Filter
open scoped Topology InnerProductSpace

open Critical Critical.Interaction MeasureTheory QFTInfra.Foundation
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress (magneticExtension)
open Stress.Insertion.Radial (flow)
open Stress.Multiple.Expansion.Window (width)
open Planar.Recovery.Layer.Match.Sphere (rev)

variable {S : LatticeFamily} {b : ℕ → Length.Band} {a z : ℕ → Spacing} {Δ : ℝ}
  {L : ℕ → Infrared.Row} {G : ℝ → ℝ} {H : Dipole} {r u w : ℕ → ℝ}
  {Y : FieldLaw 2} {K : Kernel 2} {μ : FieldLaw 2}

open Dose.Leg (Magnetic)
open Stress.Multiple.Expansion.Window (Block)
open Stress.Shear.Net.Window (radial)
variable {p C M E : ℝ} {n : ℕ} {P : Block} {φ : ℕ → ℕ} {v : ℕ → Magnetic K Δ}

theorem limit (hS : IsRawField S) (h : Reheat.Realization S b a z Y) (hs : Scales Y Δ)
    (g : Chart μ K Δ) (ha : Aligned L b a u) (hb : ∀ i, (L i).β = (b i).val)
    (ht : Expansion.Trial L G H r u w Δ p C M E n) (hC : 0 < C)
    (hφ : StrictMono φ) (hr : Expansion.Represents g.image (form hS Δ a z L G H r w) φ v)
    (hp : Remote P) (j : ℕ) :
    Tendsto (Removal.response hS Δ a z L G H r w P j ∘ φ) atTop
      (𝓝 ⟪v j,radial K Δ (P.invert Δ)⟫_ℝ) := by
  have hf : Expansion.Lift g.image (fun _ => form hS Δ a z L G H r w j)
      (fun _ => Removal.response hS Δ a z L G H r w P j)
      (radial K Δ (P.invert Δ)) := fun _ => Removal.lift hS h hs g ha hb ht hC hp j
  exact hf.approximates.limit (u := fun _ => v j) hφ (fun _ => hr j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving
end
