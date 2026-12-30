module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Projection

/-! The same scalar estimate holds for a projection defined on
the normalized field. Both the reference reader and the whole
input line change units before applying the update. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval

open Reference MeasureTheory Critical
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Letter.Packet.Field
open Selection.Letter.Packet.Sensor (step)
open Equator.Rigid (normalizedLaw)
open Uniqueness.Rank.Radial.Wall.Read (gain)
open UniqueCFT.Report (Law)

variable {A : Type} [Fintype A] {φ : Group3 →* Equiv.Perm A} {m : ℕ}
    {T P : Reader A} {p : Law A} {s₀ κ δ r C τ γ Δ s : ℝ}
    {Q : FieldLaw 2} {c : Spacing} {U : ℝ → Reader A}
    {K : Channel (width m) A} {ℓ : Reader A → ℝ}

theorem rebase_update (Q : FieldLaw 2) (c : Spacing) (P : Reader A) (Δ : ℝ)
    (K : Channel (width m) A) : step Δ K (rebase Q c P) = rebase Q c (step Δ K P) := by
  refine reader_ext fun ω b => ?_
  rw [rebase_step,rebase_law]

theorem Affine.rebased (h : Affine T p s₀ s P) (Q : FieldLaw 2) (c : Spacing) :
    Affine (rebase Q c T) p s₀ s (rebase Q c P) :=
  fun ω => h ((c.val / gain Q) • ω)

theorem Projection.pull (h : Projection (normalizedLaw Q) (rebase Q c T)
    (fun s => rebase Q c (U s)) s₀ r C (step Δ K) ℓ) (hg : 0 < gain Q) :
    Projection (Q.map fun ω => c.val • ω) T U s₀ r C (step Δ K)
      (fun P => ℓ (rebase Q c P)) := by
  refine ⟨h.initial,?_,fun s t hs ht => ?_⟩
  · simpa only [rebase_update,distance_rebase hg] using h.center
  simpa only [rebase_update,distance_rebase hg] using h.pair s t hs ht

theorem Segment.normalized (h : Segment φ T p s₀ κ δ r U) (hg : 0 < gain Q) (hC : 0 ≤ C)
    (hc : Controls (Q.map fun ω => c.val • ω) φ T δ γ (step Δ K))
    (hb : distance (Q.map fun ω => c.val • ω) (step Δ K T) T ≤ Real.sqrt (2*τ))
    (ht : C * Real.sqrt (2*τ) < r/8 ∧ C * Real.sqrt γ * (2/s₀) ≤ 1/16)
    (hl : Projection (normalizedLaw Q) (rebase Q c T)
      (fun s => rebase Q c (U s)) s₀ r C (step Δ K) ℓ) :
    Estimate s₀ r (fun s => ℓ (step Δ K (rebase Q c (U s)))) := by
  simp only [rebase_update]
  exact h.project hC hc hb ht (hl.pull hg)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval
