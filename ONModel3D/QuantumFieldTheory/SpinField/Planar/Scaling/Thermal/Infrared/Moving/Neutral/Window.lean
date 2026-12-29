module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Neutral.Span
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Neutral.Rotation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Dense
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Neutral.Window
import Mathlib.Tactic.Linarith

/-! Restore two clock steps before testing a full interior window. Its
inversion then has support strictly outside the unit measuring cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Symmetry

open Filter
open scoped Topology InnerProductSpace

open Critical Critical.Interaction MeasureTheory QFTInfra.Foundation
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress (magneticExtension)
open Stress.Insertion.Radial (flow flow_symm)
open Stress.Multiple.Expansion.Window (Word Valid window Block Table placed_window)
open Planar.Recovery.Layer.Match.Sphere (rev)

variable {S : LatticeFamily} {b : ℕ → Length.Band} {a z : ℕ → Spacing} {Δ : ℝ}
  {L : ℕ → Infrared.Row} {G : ℝ → ℝ} {H : Dipole} {r u w : ℕ → ℝ}
  {Q : FieldLaw 2}

open Dose.Leg (Magnetic)
open Uniqueness.Rank.Radial
open Uniqueness.Rank.Radial.Wall.Read.Symmetry (point invariant_of_limit)
open Correlation (tick tick_unit)
open Stress.Shear.Net.Window (radial radial_eq)
variable {p C M E : ℝ} {n : ℕ} {φ : ℕ → ℕ} {v : ℕ → Magnetic (Reheat.componentKernel Q) Δ}

variable {J : ℝ} {g : Chart (unitLaw Q) (Reheat.componentKernel Q) Δ}

theorem neutral (hS : IsRawField S) (hQ : Q ∈ Reheat.family S) (hs : Scales Q Δ)
    (hl : 1/2 < Δ) (hu : Δ ≤ 3/4) (hc : Conformal (Reheat.componentKernel Q) Δ)
    (_hK : Dose.Leg.Geometry (Reheat.componentKernel Q) Δ)
    (hg : Reheat.Realization S b a z Q) (ha : Aligned L b a u)
    (hb : ∀ i, (L i).β = (b i).val)
    (ht : Expansion.Trial L G H r u w Δ p C M E n) (hC : 0 < C)
    (hA : ∀ i, Length.Return.Active (L i).state)
    (hφ : StrictMono φ) (hr : Expansion.Represents g.image (form hS Δ a z L G H r w) φ v)
    (hi : Wedge.Inverse (magneticExtension (Reheat.componentKernel Q)) Δ J p (v 0) tick v)
    (j : ℕ) :
    v j ∈ Dose.Leg.Insert.neutral (Reheat.componentKernel Q) Δ := by
  let K := Reheat.componentKernel Q
  have he : flow (magneticExtension K) Δ (tick 2) (v (j+2)) = v j :=
    Expansion.Represents.restore (R := fun k => form hS Δ a z L G H r w (j+k))
      (u := fun k => v (j+k)) g.conformal g.bounded (g.separates J)
      (fun k => nested hS g (j+k)) (fun k => hr (j+k)) hφ (fun k => hi.band (j+k)) 2
  refine neutral_of_spin hS hQ hs hl hu hc (point g.conformal (v j) ?_)
  intro m f hf
  let s := beat 2
  have hs' : s.val ≤ 1/2 := by change tick 2 ≤ 1/2; norm_num [tick]
  let b (i : Spin.Color m) : Word := ⟨m,i,f,hf⟩
  let A (i : Spin.Color m) := (b i).block.place Δ s 0
  let P (i : Spin.Color m) := (A i).invert Δ
  have hmem (i) : (A i).valid :=
    Uniqueness.Rank.Radial.Wall.Read.scale_valid
      (Table.ofWords_valid (fun _ : Unit => b i) (fun _ => 1)) Δ (by linarith) ()
  have htest (i) : flow (magneticExtension K) Δ (tick 2) (window (magneticExtension K) Δ i f) =
      radial K Δ ((P i).invert Δ) := by
    rw [show (P i).invert Δ = A i from Block.invert_twice (hmem i).good Δ,
      radial_eq g.conformal (hmem i)]
    exact (placed_window (r := s) g.conformal g.bounded (tick_unit 2).2 i hf).symm
  refine invariant_of_limit (n := m) (l := atTop)
    (z := fun k i => Removal.response hS Δ a z L G H r w (P i) (j+2) (φ k))
    (fun k => response_invariant hS a z hA G H r w Δ (j+2) (φ k) ((P fun _ => 0).f)) ?_
  intro i
  rw [← he,flow_symm g.conformal g.bounded (tick_unit 2),htest]
  exact Moving.limit hS hg hs g ha hb ht hC hφ hr (remote_word (b i) Δ hs') (j+2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Symmetry
end
