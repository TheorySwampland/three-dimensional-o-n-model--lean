module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Away
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Magnetic.Patch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Rows.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Rows.Extraction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Reset.Rows.Vacuum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Recover the joint conditional reference on two separated cores.
The scalar factors are magnetic while the two component references
are read on disjoint patches. Regularization is removed in vacuum
and then on the physical space by the common cyclicity test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply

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

open Rows (Sites low Strong Digits Extraction patch patch_fit referenceTable pairedTable scaleTable)

variable {F G P Q : Rows.Sites} (hf : ∀ n, F n ⊆ P n) (hg : ∀ n, G n ⊆ Q n)
    (hd : ∀ n, Disjoint (P n) (Q n)) (hR : ∀ n, P n ∪ Q n ⊆ sites t alignedPose D n)
    {k : ℕ → ℕ}

include hS ha hl hn he in
set_option maxHeartbeats 800000 in
theorem scale_reduces (hi : Expands r) (hD : Sweep.Window D) (ho : IsOpen E)
    (hDE : closure D ⊆ E) (hcyc : Dense {y | ∃ R ∈ A, y = R vac})
    (hc : compacts E ≤ A.commutant) (hm : Cover locals E M)
    {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {L : Field 2 → I} {N : Field 2 → J} {b : ∀ n, Entry.Head (F n) (P n) (k n) → I}
    {c : ∀ n, Entry.Head (G n) (Q n) (k n) → J}
    (hL : ∀ i, MeasurableSet (L ⁻¹' {i})) (hN : ∀ i, MeasurableSet (N ⁻¹' {i}))
    (hs : Strong (A := F) (P := P) (k := k) ρ π g L b)
    (ht' : Strong (A := G) (P := Q) (k := k) ρ π g N c)
    (hp : Digits ρ ν μ π g (fun n => P n \ F n) k)
    (hq : Digits ρ ν μ π g (fun n => Q n \ G n) k)
    (hu' : Digits ρ ν μ π g (fun n => sites t alignedPose D n \ (F n ∪ G n)) k)
    {u : ℝ} (hr : 0 < u) :
    Reduces realize M ((scaleTable ν hf hg hd hR k b c hr).read V) := by
  let f (p : Index) (w : Pattern (register t D k p.1)) :=
    (Reset.siteScale ν (hf p.1) (hg p.1) (hd p.1) (hR p.1)
      (k p.1) (b p.1) (c p.1) u w).re
  exact real_diagonal r hν hS ha hl hn hu hv ht he hi hD ho hDE hcyc hc hm k
    (scaleTable ν hf hg hd hR k b c hr) f (fun _ => rfl)
    (Rows.scale_signal r ((Rows.first hv).mono_right hu) hf hg hd hR hL hN hs ht' hp hq hu' hr).scalar

private theorem regularizer (ε : ℝ) (hε : 0 < ε) (C : ℝ) (hC : 0 ≤ C) :
    ∃ u : ℝ, 0 < u ∧ 4 * (ε^2/12 + ε^2/12 + u*C) ≤ ε^2 := by
  let η := ε^2/12
  let u := η / (C+1)
  have hu : 0 < u := by unfold u η; positivity
  have he : u * C ≤ η :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hu.le).trans_eq
      (div_mul_cancel₀ η (by positivity : C+1 ≠ 0))
  exact ⟨u,hu,by unfold η at he; linarith only [he]⟩

include hS ha hl hn he hd in
set_option maxHeartbeats 1200000 in
theorem pair (hi : Expands r) (hD : Sweep.Window D) (ho : IsOpen E)
    (hDE : closure D ⊆ E) (hcyc : Dense {y | ∃ R ∈ A, y = R vac})
    (hc : compacts E ≤ A.commutant) (hm : Cover locals E M)
    (hx : Extraction ρ ν π g F P k) (hy : Extraction ρ ν π g G Q k)
    (hp : Digits ρ ν μ π g (fun n => P n \ F n) k)
    (hq : Digits ρ ν μ π g (fun n => Q n \ G n) k)
    (hu' : Digits ρ ν μ π g (fun n => sites t alignedPose D n \ (F n ∪ G n)) k)
    (hloc : Acts realize M t D
      ((referenceTable ν hf k).read V * (referenceTable ν hg k).read V)) :
    Acts realize M t D
      ((referenceTable (A := fun n => F n ∪ G n) ν
        (fun n => Reset.core_subset (hf n) (hg n) (hR n)) k).read V) := by
  let hfg (n : ℕ) := Reset.core_subset (hf n) (hg n) (hR n)
  let T := referenceTable ν hfg k
  intro Y hY
  apply Local.of_vacuum (C := 1) hcyc
  intro ε hε
  have hη : 0 < ε^2/12 := by positivity
  obtain ⟨I,fI,dI,L,b,hL,hs,hb⟩ := hx _ hη
  obtain ⟨J,fJ,dJ,N,c,hN,ht',hc'⟩ := hy _ hη
  obtain ⟨u,hr,hδ⟩ := regularizer ε hε (Fintype.card I + Fintype.card J) (by positivity)
  let W := pairedTable ν hf hg hd hR k b c hr
  have hW := Rows.low_mem hv W
  have hΔ := Rows.region_sub hW (Rows.low_mem hv T)
  refine ⟨W.read V,Rows.norm_pairedTable_read ν hf hg hd hR k b c hr,?_,
    commutant_on hν hu hv ht hc hD hDE _ ((region V (patch (sites t alignedPose D)) (patch_fit hv _)).mul_mem
      hΔ (Rows.region_star hΔ)),?_⟩
  · have hcut := scale_reduces r hν hS ha hl hn hu hv ht he hf hg hd hR hi hD ho hDE hcyc hc hm
      hL hN hs ht' hp hq hu' hr
    have hcomm := hY.commute hD (Rows.low_mem hv (scaleTable ν hf hg hd hR k b c hr))
    unfold W
    rw [Rows.pairedTable_factor ν hf hg hd hR k b c hr hv]
    exact (hloc Y hY).sandwich hcut hcut hcomm
  · have h₁ : star (W.read V) = W.read V :=
      Rows.pairedTable_selfAdjoint ν hf hg hd hR k b c hr hv
    have h₂ : star (T.read V) = T.read V := reference_star hv ν hfg k
    change ‖star (W.read V) (realize vac) - star (T.read V) (realize vac)‖ ≤ ε
    rw [h₁,h₂,Loop.Time.Light.Plane.realize_origin,norm_sub_rev]
    have hbound := (Rows.pairedTable_vacuum hν hu hv hf hg hd hR hr hb hc').trans hδ
    exact le_of_sq_le_sq hbound hε.le

end Magnetic

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply
end
