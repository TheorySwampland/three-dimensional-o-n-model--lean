module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Detector.Scale
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Dense

/-! A fourfold dilation reads a Euclidean exterior block on a cube two layers deeper.
The same change of scale restores the lattice reading and its radial limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Kelvin

open Filter
open scoped Topology InnerProductSpace

open Critical Critical.Interaction MeasureTheory QFTInfra.Foundation
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress (magneticExtension)
open Stress.Insertion.Radial (flow flow_symm)
open Stress.Multiple.Expansion.Window (Block width)
open Planar.Recovery.Layer.Match.Sphere (rev scale_support)
open Dose.Leg (Magnetic)
open Correlation (tick tick_unit tick_add)
open Stress.Shear.Net.Window (radial)

variable {S : LatticeFamily} {b : ℕ → Length.Band} {a z : ℕ → Spacing} {Δ : ℝ}
  {L : ℕ → Infrared.Row} {G : ℝ → ℝ} {H : Dipole} {r u w : ℕ → ℝ}
  {Y : FieldLaw 2} {K : Kernel 2} {μ : FieldLaw 2} {J p C M E : ℝ}
  {n : ℕ} {P : Block} {φ : ℕ → ℕ} {v : ℕ → Magnetic K Δ}

theorem exterior_limit (hS : IsRawField S) (h : Reheat.Realization S b a z Y) (hs : Scales Y Δ)
    (g : Chart μ K Δ) (ha : Aligned L b a u) (hb : ∀ i, (L i).β = (b i).val)
    (ht : Expansion.Trial L G H r u w Δ p C M E n) (hC : 0 < C)
    (hφ : StrictMono φ) (hr : Expansion.Represents g.image (form hS Δ a z L G H r w) φ v)
    (hi : Wedge.Inverse (magneticExtension K) Δ J p (v 0) tick v)
    (hK : Dose.Leg.Geometry K Δ) (hp : Stress.Shear.Net.Window.Exterior P) (j : ℕ) :
    Tendsto (Removal.response hS Δ a z L G H r w P j ∘ φ) atTop
      (𝓝 ⟪v j,radial K Δ (P.invert Δ)⟫_ℝ) := by
  let t := rev (beat 2)
  have ht4 : t.val = 4 := by norm_num [t, rev, beat, tick]
  have hquarter : t.val⁻¹ = tick 2 := inv_inv _
  have ht1 : 1 ≤ t.val := by rw [ht4]; norm_num
  have hP : Remote (P.place Δ t 0) := by
    refine ⟨hp.compact.place Δ t 0, fun i x hx => ?_⟩
    obtain ⟨y, hy, rfl⟩ := scale_support Δ t (hp.compact i) hx
    change 1 < ‖t.val • y‖
    rw [norm_smul, Real.norm_of_nonneg t.property.le, ht4]
    exact ((hp.outer i y hy).trans_le (Collision.Ring.radius_le_two_norm y)).trans_le
      (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg y))
  have hbeat : width t (beat (j+2)) = beat j := by
    apply Subtype.ext
    change (tick 2)⁻¹ * tick (j+2) = tick j
    rw [tick_add, mul_left_comm, inv_mul_cancel₀ (tick_unit 2).1.ne', mul_one]
  have hread (i : ℕ) :
      Removal.response hS Δ a z L G H r w (P.place Δ t 0) (j+2) i =
        Removal.response hS Δ a z L G H r w P j i := by
    apply congrArg (Infrared.pairing (L i).state (source L G H r w i))
    change sample hS (scaledMesh (beat (j+2)) (a i)) (scaledUnit Δ (beat (j+2)) (z i))
      ((word P).shrink Δ t) = sample hS (scaledMesh (beat j) (a i)) (scaledUnit Δ (beat j) (z i))
        (word P)
    rw [sample_twice hS Δ _ _ _ _ (X := word P) hp.compact, hbeat]
  have he : flow (magneticExtension K) Δ (tick 2) (v (j+2)) = v j :=
    Expansion.Represents.restore (R := fun k => form hS Δ a z L G H r w (j+k))
      (u := fun k => v (j+k)) g.conformal g.bounded (g.separates J)
      (fun k => nested hS g (j+k)) (fun k => hr (j+k)) hφ (fun k => hi.band (j+k)) 2
  have hl := Moving.limit hS h hs g ha hb ht hC hφ hr hP (j+2)
  rw [Detector.radial_place hK hp ht1, hquarter,
    ← flow_symm hK.conformal hK.bounded (tick_unit 2), he] at hl
  exact hl.congr fun i => hread (φ i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Kelvin
end
