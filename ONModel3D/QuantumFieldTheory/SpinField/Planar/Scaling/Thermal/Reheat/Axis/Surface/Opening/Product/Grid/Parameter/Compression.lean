module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Grid.Parameter.Reference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Grid.Parameter.Digits
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Clamp.Recover

/-! The same regular parameter supplies the inner conditional
coefficients and the joint reference. This gives the physical
compression identity for any reading on the original compact set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Grid.Parameter

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Plane.Bridge (Config)
open Length (Band)
open Equator.Contact Equator.Contact.Outer Equator.Contact.Outer.Multiply
open Equator.Contact.Outer.Multiply.Grid Equator.Contact.Outer.Multiply.Grid.Parameter
open Equator.Loop.Time.Light
open UniqueCFT.Entropy
open Set
open Recovery.Plane.Contact (exceptional)
open Recovery.Strong.Mesh (field)
open scoped Topology

variable {K E : Set ℂ} (g : Collar K E)
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Config} {G : Ξ → Field 2}
    {β : ℕ → Band} {S : LatticeFamily} {z : ℕ → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2}
    (r : Realization ρ β μ π G (fun i => field S (fun _ => z i) (a i)))
    (hS : IsRawField S) (hβ : Reheat.Realization S β a z μ)
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {V : Ultrafilter Index} (hv : (V : Filter Index) ≤ mesh U)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)
    (hi : Expands r) {w : ℝ} (hw : w ∈ Ioo (0:ℝ) 1)
    (hreg : ∀ i : Domain, w ∉ exceptional μ (g.region i))

local notation "realize" => Surface.Plane.realize β hv (ht.mono_left hu)
local notation "vac" => Surface.Plane.origin β hv (ht.mono_left hu)
local notation "compacts" => Surface.Plane.compactNet β hv (ht.mono_left hu)
local notation "locals" => Surface.Plane.localNet β hv (ht.mono_left hu)

variable {M : VonNeumannAlgebra (Surface.Plane.Hilbert β hv (ht.mono_left hu))}
    {Y : Ultra.Space V Wave.Layer →L[ℂ] Ultra.Space V Wave.Layer} {R : Set ℂ}

local notation "Aₛ" => sites t alignedPose (g.A w)
local notation "Cₛ" => sites t alignedPose (g.C w)
local notation "Bₛ" => sites t alignedPose (g.B w)
local notation "Dₛ" => sites t alignedPose (g.D w)

include r hS hβ hu hv ht he hi hw hreg in
set_option maxHeartbeats 1600000 in
theorem coefficients (hq : ∀ i, Aₛ i ⊆ Bₛ i) :
    Product.Magnetic.Coefficients ρ μ β π G V Dₛ hq := by
  have hA := g.A_window w
  have hB := g.B_window w
  have hC : Sweep.Window (g.C w) := g.region_window (.inl 1) w
  have hD := g.D_window w
  have hAC : g.A w ⊆ g.C w := subset_closure.trans (g.nested w).2.1
  have hCB : g.C w ⊆ g.B w :=
    subset_closure.trans ((g.nested w).2.2.1.trans interior_subset)
  have hBD : g.B w ⊆ g.D w := subset_closure.trans (g.nested w).2.2.2.1
  have hj := (Multiply.Rows.first hv).mono_right hu
  intro I _ _ L hL u hpos
  filter_upwards [inner_digits g r hS hβ ht he hi hw hreg] with
    k ⟨htD,htC,htV,htU,htZ,hex⟩
  intro b hb d hd T i j
  refine Product.Coefficient.rimCoefficient r hj
    (fun n => Finset.Subset.refl (Aₛ n)) (sites_mono hC hAC t alignedPose)
    (sites_mono hB hCB t alignedPose) hd b hL hb htZ i j hpos T ?_
  exact Product.Coefficient.coefficient_limit r hS hβ ht he hi hj
    hA hC hB hD hAC hCB hBD (g.inner_separated w) k htZ
    (g.C_open w) ((g.D_open w).sdiff (g.A_closed w)) htD htC htV htU hex b hL hb i j

include r hS hβ hu hv ht he hi hw hreg in
set_option maxHeartbeats 1100000 in
theorem compression (hK : K.Nonempty) (ho : IsOpen E)
    (hsep : ∀ X ∈ compacts E, X vac = 0 → X = 0) (hm : Multiply.Magnetic.Cover locals E M)
    (hR : IsCompact R) (hDR : Disjoint (closure (g.D w)) R)
    {X : Ultra.Space V Wave.Layer →L[ℂ] Ultra.Space V Wave.Layer}
    (hX : Supported V t K X) (hY : Supported V t R Y) (hmethod : Multiply.Grid.Method realize t R) :
    Local realize M Y X := by
  have hD := g.D_window w
  have hA := g.A_window w
  have hB := g.B_window w
  have hAB : g.A w ⊆ g.B w :=
    ((subset_closure.trans (g.nested w).2.1).trans subset_closure).trans
      ((g.nested w).2.2.1.trans interior_subset)
  have hq := sites_mono hB hAB t alignedPose
  have haway := hY.away hD (by rwa [hR.isClosed.closure_eq])
  have href := reference g r hS hβ hu hv ht he hi hw hreg hK ho hsep hm hR hDR hY hmethod
  obtain ⟨P,_,⟨Z,hZ,rfl⟩,hP⟩ := hX
  have hz : Wave.On V (Multiply.Rows.patch Aₛ) Z := by
    refine hZ.mono ?_ (Multiply.Rows.patch_fit hv _)
    filter_upwards [hP] with p hp
    apply Equator.Plane.block_mono le_rfl
    intro x hx
    exact (Equator.Loop.Time.Lower.Surface.fixed_test (t := t) hA p.1 p.2.1 x).mpr
      (interior_subset ((g.nested w).1 (hp x hx)))
  refine Product.Magnetic.local_of_coefficients r hS hβ hu hv ht he hi hB hD
    (g.D_open w) (g.nested w).2.2.2.1 ho (g.nested w).2.2.2.2 hsep hm
    (tracks g r hS hβ ht he hi hw hreg (.inl 0)) hq
    (fun _ h => haway.commute hD h) ?_
    (coefficients g r hS hβ hu hv ht he hi hw hreg hq) hz
  filter_upwards [href] with k ⟨_,hk⟩ using hk

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Grid.Parameter
end
