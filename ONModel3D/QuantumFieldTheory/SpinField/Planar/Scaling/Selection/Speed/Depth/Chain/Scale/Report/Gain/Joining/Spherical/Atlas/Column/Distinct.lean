module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Column.Monomial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Column.Apart

/-! Injective locations for the complete array, including arbitrary
multiplicities within each individual bump. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open Network Letter.Period.Magnetic
open Filter MeasureTheory
open scoped Topology Classical

namespace Column

variable {Ω Λ E G : Type} [MeasurableSpace Ω] [MeasurableSpace Λ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]

open Network.Flow Network.Flow.Slot Calibration.High Acceleration
open Network.Eliminate (low)

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {Q : FieldLaw 2} {Δ p d u : ℝ} {η : Wide}
    [FiniteDimensional ℝ (low Q Δ p)] (X : Supply κ Q Δ p d u η)

local notation "W" => Mass X.F u
local notation "V" => (κ → ℝ)
local notation "L" => low Q Δ p

open Critical (Spacing)
open QFTInfra.Foundation (Point)
open Mobius (Inner)
open Mobius.Table (Clean Converges state monic)
open Equator.Rigid (normalizedKernel)
open Stress.Geometry (continuous_radius)

variable {n : ℕ}

local notation "K" => normalizedKernel Q
local notation "R" => QFTInfra.Foundation.radius

open Letter.Period.Magnetic.Initial
open Letter.Period.Magnetic.Placement (Layout)
open Letter.Period.Magnetic.Packing (Points)
open Finset

variable (t : Kit X.F u Δ η)

open Reference.Observation (sine sine_bound)
open Letter.Packet.Field.Plane (mirrorField mirror_apply mirrorTest)
open Planar.Recovery.Strong.Magnetic (info evaluate)
open Stress (ConformalLaw)

variable {X t}

open Metric

variable {μ : FieldLaw 2} (s : Resolution) (hc : ConformalLaw μ Δ)
    (m : ℕ)
namespace Selected
open Expansion

variable (c : Selected X t) (S : Finset (Fin (s.count m))) (a : S → Index Q Δ p)

theorem unique_slot {j l : Fin (Expansion.count (c.width s m S a))} {x y : Point 2}
    (hx : ‖x‖ ≤ t.q) (hy : ‖y‖ ≤ t.q)
    (h : (c.array s hc m S a j).site x = (c.array s hc m S a l).site y) : j = l := by
  let e := Fintype.equivFin (Copies (c.width s m S a))
  obtain ⟨⟨i,r⟩,rfl⟩ := e.surjective j
  obtain ⟨⟨k,b⟩,rfl⟩ := e.surjective l
  simp only [array,e,Equiv.symm_apply_apply] at h
  unfold direct at h
  have hu := (c.probes (a i)).2.local_site s hc m i (j := r) hx
  have hv := (c.probes (a k)).2.local_site s hc m k (j := b) hy
  have he : i = k := by
    by_contra hn
    rw [h] at hu
    exact Set.disjoint_left.mp (s.cap_separate m (Subtype.val_injective.ne hn)) hu hv
  subst k
  have h' := (c.probes (a i)).2.identify s hc m i (j := r) (l := b) hx hy h
  exact congrArg e (Sigma.ext rfl (heq_of_eq h'))

theorem distinct (k : Fin (Expansion.count (c.width s m S a)) → ℕ) (x : Tuple k)
    (hx : ∀ i, Good t.q (x i)) :
    Function.Injective (fun j => (c.array s hc m S a (Expansion.source k j)).site (flatten k x j)) := by
  intro j l h
  let e := Fintype.equivFin (Copies k)
  obtain ⟨⟨i,r⟩,rfl⟩ := e.surjective j
  obtain ⟨⟨p',b⟩,rfl⟩ := e.surjective l
  simp only [Expansion.source,e,Equiv.symm_apply_apply,flatten_apply] at h
  have he := c.unique_slot s hc m S a (hx i r).1 (hx p' b).1 h
  subst p'
  have hin : x i r = x i b := (c.array s hc m S a i).leg.valid.injective
    (mem_closedBall_zero_iff.mpr (hx i r).1) (mem_closedBall_zero_iff.mpr (hx i b).1) h
  have hr : r = b := by
    by_contra hn
    have hp := ((Packing.lt_nearest _ _ _).mp (hx i r).2).2 b
      (mem_erase.mpr ⟨Ne.symm hn,mem_univ b⟩)
    exact (dist_pos.mp hp) hin
  exact congrArg e (Sigma.ext rfl (heq_of_eq hr))

end Selected
end Column

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
