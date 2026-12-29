module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Pulse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Expansion.Orbit
import Mathlib.Tactic.Ring

/-! Reuse each observation on the next dyadic mesh. The sample is
identical on the lattice and the radial image is dilated by one half. -/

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

open Correlation (tick tick_unit tick_add)
open Planar.Recovery.Layer.Match.Sphere renaming Row → Reading

def unitLaw (Y : FieldLaw 2) := Y.map (fun ω => Real.sqrt 2 • ω)

theorem beat_le (j : ℕ) : (beat j).val ≤ 1 := (tick_unit j).2

theorem sample_twice (hS : IsRawField S) (Δ : ℝ) (r t a z : Spacing)
    {X : Reading} (hx : X.compact) :
    sample hS (scaledMesh r a) (scaledUnit Δ r z) (X.shrink Δ t) =
      sample hS (scaledMesh (width t r) a) (scaledUnit Δ (width t r) z) X := by
  have he : scaledMesh t (scaledMesh r a) = scaledMesh (width t r) a := by
    apply Subtype.ext
    change a.val/r.val/t.val = a.val / (t.val*r.val)
    simp only [div_eq_mul_inv,mul_inv]
    ring
  have hu : scaledUnit Δ t (scaledUnit Δ r z) = scaledUnit Δ (width t r) z := by
    apply Subtype.ext
    change t.val^Δ * (r.val^Δ*z.val) = (t.val*r.val)^Δ * z.val
    rw [Real.mul_rpow t.property.le r.property.le,mul_assoc]
  rw [← sample_scale hS (scaledMesh r a) (scaledUnit Δ r z) hx Δ t,he,hu]

theorem beat_double (j : ℕ) : width (rev (beat 1)) (beat (j+1)) = beat j := by
  apply Subtype.ext
  change (tick 1)⁻¹ * tick (j+1) = tick j
  rw [tick_add,mul_left_comm,inv_mul_cancel₀ (tick_unit 1).1.ne',mul_one]

theorem duplicate (hS : IsRawField S) (h : Chart μ K Δ) (a z : ℕ → Spacing) (j : ℕ) (A : Test) :
    ∃ B : Test, h.image B = flow (magneticExtension K) Δ (tick 1) (h.image A) ∧
      ∀ i, pulse hS Δ a z (j+1) i B = pulse hS Δ a z j i A := by
  induction A using Finsupp.induction_linear with
  | zero => exact ⟨0,by simp,by simp⟩
  | add X Y hx hy =>
    obtain ⟨U,hu,hu'⟩ := hx
    obtain ⟨V,hv,hv'⟩ := hy
    refine ⟨U+V,by rw [map_add,hu,hv,map_add,map_add],fun i => ?_⟩
    rw [map_add,hu',hv',map_add]
  | single X c =>
    let t := beat 1
    have ht : t.val ≤ 1 := beat_le 1
    let Y := X.expand Δ (rev t) (Chart.rev_upper ht)
    refine ⟨Finsupp.single Y c,?_,fun i => ?_⟩
    · rw [h.image_atom,h.image_atom,map_smul]
      exact congrArg (c • ·) (h.expand X t ht)
    rw [pulse,pulse,observe_atom,observe_atom]
    unfold Y t
    rw [Cell.expand_row,sample_twice hS Δ _ _ _ _ X.good.compact,beat_double]

theorem nested (hS : IsRawField S) (h : Chart μ K Δ) :
    Expansion.Nested h.image (form hS Δ a z L G H r w) := by
  intro j A
  obtain ⟨B,hB,hp⟩ := duplicate hS h a z j A
  refine ⟨B,hB,tendsto_const_nhds.congr fun i => ?_⟩
  rw [eq_comm,sub_eq_zero]
  exact congrArg (linearPair (L i).state (source L G H r w i)) (hp i).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving
end
