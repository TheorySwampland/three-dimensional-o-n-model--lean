module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Magnetic.Patch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Rows.Distance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Rows.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Away

/-! Recover the joint conditional reference on two separated cores.
The scalar factors are magnetic while the two component references
are read on disjoint patches. Regularization is removed in vacuum
and then on the physical space by the common cyclicity test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Magnetic

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open Equator.Plane.Bridge (Config)
open Length (Band)
open Equator.Contact.Outer Equator.Contact.Outer.Multiply
open Equator.Loop.Time.Light
open UniqueCFT.Entropy
open Set
open Equator.Loop.Time.Light.Recover
open Equator.Contact.Outer.Multiply.Magnetic
open Recovery.Strong.Mesh (field)
local notation "Pattern" => UniqueCFT.Entropy.Pattern
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Config} {g : Ξ → Field 2}
    {β : ℕ → Band} {S : LatticeFamily} {z : ℕ → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2}
    (r : Realization ρ β μ π g (fun i => field S (fun _ => z i) (a i)))
    (hS : IsRawField S) (hR : Reheat.Realization S β a z μ)
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {V : Ultrafilter Index} (hv : (V : Filter Index) ≤ mesh U)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)

local notation "realize" => Surface.Plane.realize β hv (ht.mono_left hu)
local notation "vac" => Surface.Plane.origin β hv (ht.mono_left hu)

local notation "compacts" => Surface.Plane.compactNet β hv (ht.mono_left hu)
local notation "locals" => Surface.Plane.localNet β hv (ht.mono_left hu)

variable {D E : Set ℂ}
    {A M : VonNeumannAlgebra (Surface.Plane.Hilbert β hv (ht.mono_left hu))}

open Multiply.Rows (Sites low Strong patch patch_fit)
open Product.Rows (Digits Extraction referenceTable pairedTable scaleTable)

variable {F G P Q : Sites} (hf : ∀ n, F n ⊆ P n) (hg : ∀ n, G n ⊆ Q n)
    (hd : ∀ n, Disjoint (P n) (Q n)) (hcover : ∀ n, P n ∪ Q n ⊆ sites t alignedPose D n)
    {k : ℕ → ℕ}

include hS hR he in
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
    (hp : Digits ρ β μ π g (fun n => P n \ F n) k)
    (hq : Digits ρ β μ π g (fun n => Q n \ G n) k)
    (hu' : Digits ρ β μ π g (fun n => sites t alignedPose D n \ (F n ∪ G n)) k)
    {u : ℝ} (hr : 0 < u) :
    Reduces realize M ((scaleTable β hf hg hd hcover k b c hr).read V) := by
  let f (p : Index) (w : Pattern (register t D k p.1)) :=
    (Reset.siteScale (XY.freeState (β p.1)) (hf p.1) (hg p.1) (hd p.1) (hcover p.1)
      (k p.1) (b p.1) (c p.1) u w).re
  exact real_diagonal r hS hR hu hv ht he hi hD ho hDE hcyc hc hm k
    (scaleTable β hf hg hd hcover k b c hr) f (fun _ => rfl)
    (Product.Rows.scale_signal r ((Multiply.Rows.first hv).mono_right hu) hf hg hd hcover hL hN hs ht' hp hq hu' hr).scalar

variable {Y : Ultra.Space V Wave.Layer →L[ℂ] Ultra.Space V Wave.Layer}

set_option maxHeartbeats 550000 in
theorem reference_of (hD : Sweep.Window D) (hDE : closure D ⊆ E)
    (hcyc : Dense {y | ∃ R ∈ A, y = R vac}) (hc : compacts E ≤ A.commutant)
    (hf : ∀ i, F i ⊆ sites t alignedPose D i)
    (h : ∀ ε : ℝ, 0 < ε → ∃ W : Multiply.Rows.Table (low (sites t alignedPose D) k),
      ‖W.read V‖ ≤ 1 ∧ IsSelfAdjoint (W.read V) ∧ Local realize M Y (W.read V) ∧
      let Ω := Ultra.vector V (Surface.state β)
      ‖(referenceTable β hf k).read V Ω - W.read V Ω‖^2 ≤ ε) :
    Local realize M Y ((referenceTable β hf k).read V) := by
  apply Local.of_vacuum (C := 1) hcyc
  intro ε hε
  obtain ⟨W,hn,hW,hl,hb⟩ := h (ε^2) (sq_pos_of_pos hε)
  let T := referenceTable β hf k
  have hΔ := Multiply.Rows.region_sub (Multiply.Rows.low_mem hv W) (Multiply.Rows.low_mem hv T)
  refine ⟨W.read V,hn,hl,commutant_on (β := β) hu hv ht hc hD hDE _
    ((region V (patch (sites t alignedPose D)) (patch_fit hv _)).mul_mem
      hΔ (Multiply.Rows.region_star hΔ)),?_⟩
  have h₁ : star (W.read V) = W.read V := hW
  have h₂ : star (T.read V) = T.read V := Product.Rows.reference_star hv β hf k
  change ‖star (W.read V) (realize vac) - star (T.read V) (realize vac)‖ ≤ ε
  rw [h₁,h₂,Surface.Plane.realize_origin,norm_sub_rev]
  exact le_of_sq_le_sq hb hε.le

include hS hR he hd in
set_option maxHeartbeats 1000000 in
theorem pair_local (hi : Expands r) (hD : Sweep.Window D) (ho : IsOpen E)
    (hDE : closure D ⊆ E) (hcyc : Dense {y | ∃ R ∈ A, y = R vac})
    (hc : compacts E ≤ A.commutant) (hm : Cover locals E M)
    (hY : Away V t D Y)
    (hx : Extraction ρ β π g F P k) (hy : Extraction ρ β π g G Q k)
    (hp : Digits ρ β μ π g (fun n => P n \ F n) k)
    (hq : Digits ρ β μ π g (fun n => Q n \ G n) k)
    (hu' : Digits ρ β μ π g (fun n => sites t alignedPose D n \ (F n ∪ G n)) k)
    (hloc : Local realize M Y
      ((referenceTable β hf k).read V * (referenceTable β hg k).read V)) :
    Local realize M Y
      ((referenceTable (A := fun n => F n ∪ G n) β
        (fun n => Reset.core_subset (hf n) (hg n) (hcover n)) k).read V) := by
  apply reference_of (β := β) hu hv ht hD hDE hcyc hc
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
  refine ⟨pairedTable β hf hg hd hcover k b c hr,Product.Rows.norm_pairedTable_read β hf hg hd hcover k b c hr,
    Product.Rows.pairedTable_selfAdjoint β hf hg hd hcover k b c hr hv,?_,?_⟩
  · have hcut := scale_reduces r hS hR hu hv ht he hf hg hd hcover hi hD ho hDE hcyc hc hm
      hL hN hs ht' hp hq hu' hr
    have hcomm := hY.commute hD (Multiply.Rows.low_mem hv (scaleTable β hf hg hd hcover k b c hr))
    rw [Product.Rows.pairedTable_factor β hf hg hd hcover k b c hr hv]
    exact hloc.sandwich hcut hcut hcomm
  · refine (Product.Rows.pairedTable_vacuum β hu hv hf hg hd hcover hr hb hc').trans ?_
    change 4 * (η + η + u*C) ≤ ε
    unfold η at hδ ⊢
    linarith only [hδ]

def Active {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {V : Ultrafilter Index} (S : H →ₗᵢ[ℂ] Ultra.Space V Wave.Layer)
    (M : VonNeumannAlgebra H) (β : ℕ → Band) (t : ℕ → ℝ)
    (Y : Ultra.Space V Wave.Layer →L[ℂ] Ultra.Space V Wave.Layer) (B D : Set ℂ) : Prop :=
  ∀ᶠ k in Multiply.Rows.depth, ∃ h : ∀ i, sites t alignedPose B i ⊆ sites t alignedPose D i,
    Local S M Y ((Product.Rows.referenceTable β h k).read V)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Magnetic
end
