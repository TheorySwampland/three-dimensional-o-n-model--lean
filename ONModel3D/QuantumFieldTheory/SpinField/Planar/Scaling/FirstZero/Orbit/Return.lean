module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Continuous
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Strict
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Return.Shift
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Return.Selection
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Return.Determine

/-! Return in both directions preserves all fixed magnetic words as
well as the unit-distance collision coefficients. These are separate
readings: continuity of fixed words alone would not imply the latter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit

open Critical NonGaussian Collision Filter QFTInfra.Foundation
open Return (Tail shift)
open scoped Topology

structure Cycle where
  main : Tail
  inward : Tail
  outward : Tail

def Cycle.up (q : Cycle) (n : ℕ) : Tail := shift^[n] q.main
def Cycle.down (q : Cycle) (n : ℕ) : Tail := shift.symm^[n] q.main

structure Recurrent (ν : State) (S : LatticeFamily) (z : UnitFn)
    (F : Tail → FieldLaw 2) (Δ : ℝ) (q : Cycle) : Prop where
  sample : ∀ U, Sample ν S z (F U) Δ U
  small : Tendsto q.down (q.inward.val : Filter ℕ) (𝓝 q.main)
  large : Tendsto q.up (q.outward.val : Filter ℕ) (𝓝 q.main)
  lower : ∀ k, Tendsto (fun n => unitReading (F (q.down n)) k)
    (q.inward.val : Filter ℕ) (𝓝 (unitReading (F q.main) k))
  upper : ∀ k, Tendsto (fun n => unitReading (F (q.up n)) k)
    (q.outward.val : Filter ℕ) (𝓝 (unitReading (F q.main) k))
  strict : ∀ e : SpinSpace 2, ‖e‖ = 1 → ∀ f : Fin 4 → RealTest, IsQuartet f →
    fourthCumulant (F q.main) e f < 0

variable {ν : State} {S : LatticeFamily} {p : RealTest} {d : Spacing} {Δ : ℝ}
  {D : Set (Point 2)} {A : Source}

theorem family (h : Regular ν (adjust d (probeUnit ν S p)) Δ) (hS : IsRawField S)
    (hp : p ≠ 0) (hg : GridLimit ν (adjust d (probeUnit ν S p)) (powerKernel Δ)) :
    ∃ F : Tail → FieldLaw 2, (∀ U, F U ∈ cluster ν S p d) ∧
      ∀ U, Sample ν S (adjust d (probeUnit ν S p)) (F U) Δ U := by
  let z := adjust d (probeUnit ν S p)
  have hex (U : Tail) : ∃ μ ∈ cluster ν S p d,
      HasFieldLimit (U.val : Filter ℕ) (lawAt ν S z) μ := by
    refine Return.determine (X := lawAt ν S z) (K := cluster ν S p d)
      (fun n => (law_regular h.free hS z (Harmonic.Magnetic.mesh n)).products)
      (fun a ha => ?_) U
    obtain ⟨k, μ, hk, hm, hl⟩ := extract h.free hS hp d
      (a := Harmonic.Magnetic.mesh ∘ a) (Harmonic.Magnetic.vanishing ha)
    exact ⟨k, μ, hk, hm, hl⟩
  choose F hm hl using hex
  exact ⟨F, hm, fun U => ⟨h, hS, hg, hl U, reconstruct h.free hS hp (hm U),
    unit_cluster h hS hp hg (hm U), regular_cluster h.free hS hp (hm U)⟩⟩

theorem recurrent (h : Regular ν (adjust d (probeUnit ν S p)) Δ) (hS : IsRawField S)
    (hp : p ≠ 0) (hg : GridLimit ν (adjust d (probeUnit ν S p)) (powerKernel Δ))
    (ho : IsOpen D) (hne : D.Nonempty) (ha : SupportedIn D A)
    (hl : LocalConvergence ν S p D A) :
    ∃ (F : Tail → FieldLaw 2) (q : Cycle), F q.main ∈ cluster ν S p d ∧
      Recurrent ν S (adjust d (probeUnit ν S p)) F Δ q := by
  obtain ⟨F, hm, hF⟩ := family h hS hp hg
  have hb (k : ℕ) : @Measurable Tail ℝ (borel Tail) _ (fun U => unitReading (F U) k) :=
    measurable_reading hF k (fun U => (hF U).repeat_reading k Pole.tip_ne_zero.symm)
  obtain ⟨U, V, W, hV, hW, hu, hd, hcu, hcd⟩ :=
    Return.selection shift (fun k U => unitReading (F U) k) hb
  obtain ⟨B, hB, ⟨t, ht, hlim⟩, _⟩ := positive_parameter h.free hS hp ho hne ha hl
  have hpos : 0 < first (F U) B := by
    rw [first_cluster h.free hS hp (hm U) hB.valid hlim]
    exact mul_pos (pow_pos d.property _) ht
  exact ⟨F, ⟨U, ⟨W,hW⟩, ⟨V,hV⟩⟩, hm U, hF, hd, hu, hcd, hcu,
    strict h.free hS hp (hm U) hB.valid hpos⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit
end
