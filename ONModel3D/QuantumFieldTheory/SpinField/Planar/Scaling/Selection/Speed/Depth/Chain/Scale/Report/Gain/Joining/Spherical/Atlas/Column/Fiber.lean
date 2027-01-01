module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Column.Monomial

/-! Read each site's multileg placement product using a single
slot of a physical multilinear reader. -/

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

open Function

def pack (Y : Fin (Expansion.count (c.width s m S a)) → W) (i : S) : W :=
  let P := (c.probes (a i)).2
  P.box.product η X.h.fit.one X.h.upper
    (fun j => Y (Fintype.equivFin (Copies (c.width s m S a)) ⟨i,j⟩))

theorem pack_separate (f : ContinuousMultilinearMap ℝ (fun _ : S => W) ℝ)
    (hf : ∀ (Y : S → W) (i : S), Tested (fun M => f (update Y i M))) :
    Separate (fun y => f (c.pack s m S a y)) := by
  intro Y v
  let e := Fintype.equivFin (Copies (c.width s m S a))
  obtain ⟨⟨i,j⟩,rfl⟩ := e.surjective v
  let B := (c.probes (a i)).2.box
  let Z := fun l => Y (e ⟨i,l⟩)
  obtain ⟨g,hg⟩ := hf (c.pack s m S a Y) i
  obtain ⟨p',hp⟩ := product_tested B η X.h.fit.one X.h.upper Z j g
  refine ⟨p',fun M => ?_⟩
  refine Eq.trans (congrArg (fun y : S → W => f y) ?_)
    ((hg (B.product η X.h.fit.one X.h.upper (update Z j M))).trans (hp M))
  funext k
  by_cases hk : k = i
  · subst k
    rw [update_self]
    refine congrArg (B.product η X.h.fit.one X.h.upper) ?_
    funext l
    change update Y (e ⟨i,j⟩) M (e ⟨i,l⟩) = update Z j M l
    by_cases hl : l = j
    · subst l
      simp only [update_self]
    rw [update_of_ne (e.injective.ne (show (⟨i,l⟩ : Copies (c.width s m S a)) ≠ ⟨i,j⟩
      from fun h => hl (eq_of_heq (Sigma.mk.inj_iff.mp h).2)))]
    exact (update_of_ne hl M Z).symm
  rw [update_of_ne hk]
  unfold pack
  dsimp only
  refine congrArg _ ?_
  funext l
  exact update_of_ne (e.injective.ne (fun h => hk (congrArg Sigma.fst h))) _ _

def values (j : Fin (Expansion.count (c.width s m S a))) : W :=
  t.mode (c.array s hc m S a j).color (c.rates s m S a j) Δ

theorem pack_values (i : S) :
    (c.probes (a i)).2.mass Δ =
      (c.probes (a i)).2.factor • c.pack s m S a (c.values s hc m S a) i := by
  let e := Fintype.equivFin (Copies (c.width s m S a))
  have h (z : Copies (c.width s m S a)) :
      c.values s hc m S a (e z) =
      t.mode ((c.probes (a z.1)).2.color z.2) ((c.probes (a z.1)).2.frequency z.2).val Δ := by
    unfold values array rates
    dsimp only [e]
    rw [Equiv.symm_apply_apply]
    rfl
  unfold e at h
  simp only [Packet.mass,group,Packet.factor,pack,h]

end Selected
end Column

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
