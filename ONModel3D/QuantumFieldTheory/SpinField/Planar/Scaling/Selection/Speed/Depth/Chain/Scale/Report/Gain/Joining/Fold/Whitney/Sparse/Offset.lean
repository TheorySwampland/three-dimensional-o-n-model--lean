module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Origin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Observation.Comparison

/-! Shift the support of a local reading back to a polynomial box. The same pulled test is used at the two visits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Transfer

open Critical Reference Finset PowerSeries WordJet
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Magnetic.Word.Random (Kernel)
open Magnetic.Word.Latent (add triple outcome density stage Consistent outcome_nonneg average)
open Magnetic.Word.Probe (Reads)
open Magnetic.Word.Trace (Post Near Path Support advance)
open Magnetic.Word.Toll (evaluate)
open Magnetic.Word.Observation (scalar record Charge Budget)
open Meet.Reading (project)
open scoped Classical

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J]
    {m B j n : ℕ} {K : Channel (width m) A} {S T : Finset Site} {i : ℤ}
    {F : Kernel (↥S → A) I} {G : Kernel (↥T → A) J}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Reference.Expansion ℕ A X} {s s' k : ℕ} {x x' : X}
    {M ε η α δ H : ℝ} {d N : ℕ}
open Filter Asymptotics Real
open Meet (PositiveScale depth window)
open Chain.Scale.Report.Gain.Carrier.Balance (crop)
open scoped Topology

variable {l : Filter ℕ} {w a : ℕ → ℝ} {D C r : ℕ} {v : Site} {u : ℕ → X}
    {R : ℝ}

def offset (v : Site) (f : (↥S → A) → ℝ) :=
  fun y : ↥(StatisticalMechanics.move (-v) S) → A =>
    f (crop (z := -v) (W := S) Subset.rfl y)

theorem centered_support (hS : S ⊆ StatisticalMechanics.move v (box n)) :
    StatisticalMechanics.move (-v) S ⊆ box n := by
  intro y hy
  obtain ⟨z,hz,rfl⟩ := mem_map.mp hy
  obtain ⟨x,hx,hxz⟩ := mem_map.mp (hS hz)
  change v+x = z at hxz
  change -v+z ∈ box n
  rwa [← hxz,neg_add_cancel_left]

omit [Fintype A] in
theorem offset_bound (v : Site) {f : (↥S → A) → ℝ} (hf : ∀ y, |f y| ≤ 1) :
    ∀ y, |offset v f y| ≤ 1 :=
  fun _ => hf _

theorem truncate {f g : Direction} (h : testNorm k 1 (f-g) ≤ δ) :
    |WordJet.read k f - WordJet.read k g| ≤ δ := by
  have hw := read_le_radius realNorm k (r := 1) le_rfl (f-g)
  rw [realNorm_eq,WordJet.read_sub] at hw
  exact hw.trans h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Transfer
end
