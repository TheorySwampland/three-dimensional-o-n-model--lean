module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Magnetic.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Supported
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! For one chosen exterior argument it suffices to split the
component product against that same argument. This form applies
when only one coordinate cut is available. -/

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

variable {F G P Q : Sites} {k : ℕ → ℕ}
    {Y : Ultra.Space V Wave.Layer →L[ℂ] Ultra.Space V Wave.Layer}

set_option maxHeartbeats 550000 in
theorem reference_of (hD : Sweep.Window D) (hDE : closure D ⊆ E)
    (hcyc : Dense {y | ∃ R ∈ A, y = R vac}) (hc : compacts E ≤ A.commutant)
    (hf : ∀ i, F i ⊆ sites t alignedPose D i)
    (h : ∀ ε : ℝ, 0 < ε → ∃ W : Rows.Table (low (sites t alignedPose D) k),
      ‖W.read V‖ ≤ 1 ∧ IsSelfAdjoint (W.read V) ∧ Local realize M Y (W.read V) ∧
      let Ω := Ultra.vector V Wave.state
      ‖(referenceTable ν hf k).read V Ω - W.read V Ω‖^2 ≤ ε) :
    Local realize M Y ((referenceTable ν hf k).read V) := by
  apply Local.of_vacuum (C := 1) hcyc
  intro ε hε
  obtain ⟨W,hn,hW,hl,hb⟩ := h (ε^2) (sq_pos_of_pos hε)
  let T := referenceTable ν hf k
  have hΔ := Rows.region_sub (Rows.low_mem hv W) (Rows.low_mem hv T)
  refine ⟨W.read V,hn,hl,commutant_on hν hu hv ht hc hD hDE _
    ((region V (patch (sites t alignedPose D)) (patch_fit hv _)).mul_mem
      hΔ (Rows.region_star hΔ)),?_⟩
  have h₁ : star (W.read V) = W.read V := hW
  have h₂ : star (T.read V) = T.read V := reference_star hv ν hf k
  change ‖star (W.read V) (realize vac) - star (T.read V) (realize vac)‖ ≤ ε
  rw [h₁,h₂,Loop.Time.Light.Plane.realize_origin,norm_sub_rev]
  exact le_of_sq_le_sq hb hε.le

variable (hf : ∀ n, F n ⊆ P n) (hg : ∀ n, G n ⊆ Q n)
    (hd : ∀ n, Disjoint (P n) (Q n)) (hR : ∀ n, P n ∪ Q n ⊆ sites t alignedPose D n)

include hS ha hl hn he hd in
set_option maxHeartbeats 1000000 in
theorem pair_local (hi : Expands r) (hD : Sweep.Window D) (ho : IsOpen E)
    (hDE : closure D ⊆ E) (hcyc : Dense {y | ∃ R ∈ A, y = R vac})
    (hc : compacts E ≤ A.commutant) (hm : Cover locals E M)
    (hY : Away V t D Y)
    (hx : Extraction ρ ν π g F P k) (hy : Extraction ρ ν π g G Q k)
    (hp : Digits ρ ν μ π g (fun n => P n \ F n) k)
    (hq : Digits ρ ν μ π g (fun n => Q n \ G n) k)
    (hu' : Digits ρ ν μ π g (fun n => sites t alignedPose D n \ (F n ∪ G n)) k)
    (hloc : Local realize M Y
      ((referenceTable ν hf k).read V * (referenceTable ν hg k).read V)) :
    Local realize M Y
      ((referenceTable (A := fun n => F n ∪ G n) ν
        (fun n => Reset.core_subset (hf n) (hg n) (hR n)) k).read V) := by
  apply reference_of hν hu hv ht hD hDE hcyc hc
  intro ε hε
  let η := ε / 12
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨I,fI,dI,L,b,hL,hs,hb⟩ := hx _ hη
  obtain ⟨J,fJ,dJ,N,c,hN,ht',hc'⟩ := hy _ hη
  let C : ℝ := Fintype.card I + Fintype.card J
  have hC : 0 ≤ C := by unfold C; positivity
  let u := η / (C+1)
  have hr : 0 < u := by unfold u; positivity
  have hδ : u * C ≤ η :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hr.le).trans_eq
      (div_mul_cancel₀ η (by positivity : C+1 ≠ 0))
  refine ⟨pairedTable ν hf hg hd hR k b c hr,Rows.norm_pairedTable_read ν hf hg hd hR k b c hr,
    Rows.pairedTable_selfAdjoint ν hf hg hd hR k b c hr hv,?_,?_⟩
  · have hcut := scale_reduces r hν hS ha hl hn hu hv ht he hf hg hd hR hi hD ho hDE hcyc hc hm
      hL hN hs ht' hp hq hu' hr
    have hcomm := hY.commute hD (Rows.low_mem hv (scaleTable ν hf hg hd hR k b c hr))
    rw [Rows.pairedTable_factor ν hf hg hd hR k b c hr hv]
    exact hloc.sandwich hcut hcut hcomm
  · refine (Rows.pairedTable_vacuum hν hu hv hf hg hd hR hr hb hc').trans ?_
    change 4 * (η + η + u*C) ≤ ε
    unfold η at hδ ⊢
    linarith only [hδ]

end Magnetic

open Filter UniqueCFT.Entropy Loop.Time.Light MeasureTheory
open Equator.Plane.Bridge (Config)
open Loop.Time.Lower.Surface (fixed_test)

theorem aligned_union {D E : Set ℂ} (hd : Sweep.Window D) (he : Sweep.Window E)
    (t : ℕ → ℝ) :
    sites t alignedPose (D ∪ E) = fun i => sites t alignedPose D i ∪ sites t alignedPose E i := by
  funext i
  ext x
  exact ((fixed_test (t := t) (hd.union he) i 0 x).trans
    ((or_congr (fixed_test (t := t) hd i 0 x).symm
      (fixed_test (t := t) he i 0 x).symm).trans Finset.mem_union.symm))

theorem aligned_diff {D E : Set ℂ} (hd : Sweep.Window D) (he : Sweep.Window E)
    (t : ℕ → ℝ) :
    sites t alignedPose (D \ E) = fun i => sites t alignedPose D i \ sites t alignedPose E i := by
  funext i
  ext x
  exact ((fixed_test (t := t) (hd.sdiff he) i 0 x).trans
    ((and_congr (fixed_test (t := t) hd i 0 x).symm
      (not_congr (fixed_test (t := t) he i 0 x).symm)).trans Finset.mem_sdiff.symm))

def Active {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {V : Ultrafilter Index} (S : H →ₗᵢ[ℂ] Ultra.Space V Wave.Layer)
    (M : VonNeumannAlgebra H) (ν : ProbabilityMeasure Config) (t : ℕ → ℝ)
    (Y : Ultra.Space V Wave.Layer →L[ℂ] Ultra.Space V Wave.Layer) (B D : Set ℂ) : Prop :=
  ∀ᶠ k in Rows.depth, ∃ h : ∀ i, sites t alignedPose B i ⊆ sites t alignedPose D i,
    Local S M Y ((Rows.referenceTable ν h k).read V)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply
end
