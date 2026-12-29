module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Magnetic.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Rows.Screen

/-! The commutant supplies the common cyclic tests as soon as the
vacuum separates the algebra of a bounded enlargement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply

open Submodule in
theorem commutant_dense {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {M : VonNeumannAlgebra H} {Ω : H}
    (h : ∀ X ∈ M, X Ω = 0 → X = 0) :
    Dense {y : H | ∃ X ∈ M.commutant, y = X Ω} := by
  let L : Submodule ℂ H :=
    { carrier := {y : H | ∃ X ∈ M.commutant, y = X Ω}
      zero_mem' := ⟨0,M.commutant.zero_mem,rfl⟩
      add_mem' := by
        rintro _ _ ⟨X,hX,rfl⟩ ⟨Y,hY,rfl⟩
        exact ⟨X+Y,M.commutant.add_mem hX hY,rfl⟩
      smul_mem' := by
        rintro c _ ⟨X,hX,rfl⟩
        exact ⟨c • X,M.commutant.toStarSubalgebra.smul_mem hX c,rfl⟩ }
  let P := L.topologicalClosure.starProjection
  have hp : P ∈ M := by
    apply (VonNeumannAlgebra.IsStarProjection.mem_iff isStarProjection_starProjection M).mpr
    intro X hX
    rw [Module.End.mem_invtSubmodule,Submodule.range_starProjection]
    intro x hx
    refine closure_minimal ?_ (L.isClosed_topologicalClosure.preimage X.continuous) hx
    rintro _ ⟨Y,hY,rfl⟩
    exact subset_closure (show X (Y Ω) ∈ (L : Set H) from
      ⟨X*Y,M.commutant.mul_mem hX hY,rfl⟩)
  have hv : P Ω = Ω := Submodule.starProjection_eq_self_iff.mpr
    (subset_closure (show Ω ∈ (L : Set H) from ⟨1,M.commutant.one_mem,rfl⟩))
  have he : P = 1 := sub_eq_zero.mp (h _ (M.sub_mem hp M.one_mem) (sub_eq_zero.mpr hv))
  intro x
  exact Submodule.starProjection_eq_self_iff.mp (show P x = x by rw [he]; rfl)

namespace Magnetic

open MeasureTheory Loop.Time.Light Loop.Time.Light.Recover Filter Set
open Equator.Plane.Bridge (Config)
open Recovery.Plane.Hole (Reading)
open Recovery.Separation.Transfer (Square)
open scoped Topology

open UniqueCFT.Entropy
open Equator.Plane (block)
open Recovery.Plane.Contact.Interior (Expands)
open Recovery.Plane.Contact (sampledInformation)
open Rows (varying)
open Redraw (flag)

local notation "Pattern" => UniqueCFT.Entropy.Pattern

open Critical StatisticalMechanics
open NonGaussian (betaChi)
open Recovery.Plane (Realization space project)
open Recovery.Strong.Mesh (field)
open Recovery.Plane.Footprint (completed patchGerm)
open Scaling.Selection.Letter.Packet.Field.Plane (zeroRecord zeroRecord_le)
open UniqueCFT.Entropy.Kosaki (complexVector complexVector_mem)

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Config} {g : Ξ → Field 2}
    {ν : ProbabilityMeasure Config} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2}
    (r : Realization ρ ν.toMeasure μ π g (fun i => field S z (a i)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {V : Ultrafilter Index} (hv : (V : Filter Index) ≤ mesh U)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)

local notation "realize" => Loop.Time.Light.Plane.realize hν hv (ht.mono_left hu)
local notation "vac" => Loop.Time.Light.Plane.origin hν hv (ht.mono_left hu)
local notation "mag" => Recovery.Plane.Embedding.j r hν hS ha hl hn hu hv ht he

local notation "compacts" => Loop.Time.Light.Plane.compactNet hν hv (ht.mono_left hu)
local notation "locals" => Loop.Time.Light.Plane.localNet hν hv (ht.mono_left hu)

variable {A M : VonNeumannAlgebra (Loop.Time.Light.Plane.Hilbert hν hv (ht.mono_left hu))}
    {D E : Set ℂ}

open Rows (Sites patch low depth referenceTable)
open Entry.Reveal (seen)

def Coefficients (ρ : Measure Ξ) (μ : FieldLaw 2) (ν : ProbabilityMeasure Config)
    (π : ℕ → Ξ → Config) (g : Ξ → Field 2) (V : Ultrafilter Index)
    {Q B : Sites} (P : Sites) (hq : ∀ i, Q i ⊆ B i) : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] {L : Field 2 → I},
    (∀ j, MeasurableSet (L ⁻¹' {j})) → ∀ u : ℝ, 0 < u → ∀ᶠ k in depth,
    ∀ b : ∀ i, Entry.Head (B i) (P i) (k i) → I,
      Rows.Strong (A := B) (P := P) (k := k) ρ π g L b →
      ∀ {d : ℕ → ℕ} (hd : d ≤ k) (T : Rows.Table (low Q d)) (i j : I),
        ComplexScalar ρ μ π g V (fun p σ =>
          Rows.rimCoefficient ν k b (Rows.raise hq hd T) i j u p
            (Entry.rim (B p.1) (P p.1) (k p.1) σ))

variable {Y : Ultra.Space V Wave.Layer →L[ℂ] Ultra.Space V Wave.Layer}
    {Q : Sites} {B : Set ℂ}

include hS ha hl hn he in
set_option maxHeartbeats 1500000 in
theorem local_of_coefficients (hi : Expands r) (hB : Sweep.Window B)
    (hD : Sweep.Window D) (hd : IsOpen D) (hBD : closure B ⊆ D)
    (ho : IsOpen E) (hDE : closure D ⊆ E)
    (hsep : ∀ X ∈ compacts E, X vac = 0 → X = 0) (hm : Cover locals E M)
    (hD' : ∃ J, Recovery.Plane.Transports ρ ν.toMeasure μ π g
      (fun i => seen ↑(sites t alignedPose D i)) J)
    (hq : ∀ i, Q i ⊆ sites t alignedPose B i)
    (hy : ∀ Z ∈ region V (patch (sites t alignedPose D)) (Rows.patch_fit hv _), Commute Z Y)
    (hRef : ∀ᶠ k in depth, Local realize M Y
      ((referenceTable ν (sites_mono hD (subset_closure.trans hBD) t alignedPose) k).read V))
    (hCoeff : Coefficients ρ μ ν π g V (sites t alignedPose D) hq)
    {Z : Ultra.operators Wave.Layer} (hz : Wave.On V (patch Q) Z) :
    Local realize M Y (Ultra.operator V Z) := by
  have hcyc := commutant_dense hsep
  have hc : compacts E ≤ (compacts E).commutant.commutant := by
    rw [VonNeumannAlgebra.commutant_commutant]
  have hsites := sites_mono hD (subset_closure.trans hBD) t alignedPose
  obtain ⟨J,hJ⟩ := hD'
  let _ := instMeasurableSpaceField 2
  have hprep := Rows.prepared r hν hS ha hl hn ht he alignedPose_cell hB hD hd hBD hJ
  refine Rows.of_prepared hu hv (Loop.Time.Light.Plane.realize_origin hν hv (ht.mono_left hu))
    hcyc (commutant_on hν hu hv ht hc hD hDE) hy hq hsites hprep hRef ?_ ?_ hz
  · intro I _ _ L hL
    exact Eventually.of_forall fun k b hs =>
      mask r hν hS ha hl hn hu hv ht he hi hD ho hDE hcyc hc hm hsites hL k b hs
  · intro I _ _ L hL u hr
    filter_upwards [hCoeff hL u hr] with k hk
    intro b hs d hd T i j
    exact factor r hν hS ha hl hn hu hv ht he hi hD ho hDE hcyc hc hm hsites hL k b hs
      hr (Rows.raise hq hd T) i j (hk b hs hd T i j)

end Magnetic

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply
end
