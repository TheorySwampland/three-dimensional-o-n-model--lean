module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Grid.Parameter.Reference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Grid.Parameter.Digits
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Clamp.Inner.Magnetic.Recover

/-! The same regular parameter supplies the inner conditional
coefficients and the joint reference. This gives the physical
compression identity for any reading on the original compact set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Grid.Parameter

open Critical Filter MeasureTheory Set StatisticalMechanics UniqueCFT.Entropy Loop.Time.Light
open Equator.Plane.Bridge (Config)
open NonGaussian (betaChi)
open Recovery.Plane (Realization)
open Recovery.Plane.Contact (exceptional)
open Recovery.Plane.Contact.Interior (Expands)
open Recovery.Strong.Mesh (field)
open scoped Topology

variable {K E : Set ℂ} (g : Collar K E)
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Config} {G : Ξ → Field 2}
    {ν : ProbabilityMeasure Config} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2}
    (r : Realization ρ ν.toMeasure μ π G (fun i => field S z (a i)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {V : Ultrafilter Index} (hv : (V : Filter Index) ≤ mesh U)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)
    (hi : Expands r) {w : ℝ} (hw : w ∈ Ioo (0:ℝ) 1)
    (hreg : ∀ i : Domain, w ∉ exceptional μ (g.region i))

local notation "realize" => Loop.Time.Light.Plane.realize hν hv (ht.mono_left hu)
local notation "vac" => Loop.Time.Light.Plane.origin hν hv (ht.mono_left hu)
local notation "compacts" => Loop.Time.Light.Plane.compactNet hν hv (ht.mono_left hu)
local notation "locals" => Loop.Time.Light.Plane.localNet hν hv (ht.mono_left hu)

variable {M : VonNeumannAlgebra (Loop.Time.Light.Plane.Hilbert hν hv (ht.mono_left hu))}
    {Y : Ultra.Space V Wave.Layer →L[ℂ] Ultra.Space V Wave.Layer} {R : Set ℂ}

local notation "Aₛ" => sites t alignedPose (g.A w)
local notation "Cₛ" => sites t alignedPose (g.C w)
local notation "Bₛ" => sites t alignedPose (g.B w)
local notation "Dₛ" => sites t alignedPose (g.D w)

include r hν hS ha hl hn hu hv ht he hi hw hreg in
set_option maxHeartbeats 1600000 in
theorem Collar.coefficients (hq : ∀ i, Aₛ i ⊆ Bₛ i) :
    Magnetic.Coefficients ρ μ ν π G V Dₛ hq := by
  have hA := g.A_window w
  have hB := g.B_window w
  have hC : Sweep.Window (g.C w) := g.region_window (.inl 1) w
  have hD := g.D_window w
  have hAC : g.A w ⊆ g.C w := subset_closure.trans (g.nested w).2.1
  have hCB : g.C w ⊆ g.B w :=
    subset_closure.trans ((g.nested w).2.2.1.trans interior_subset)
  have hBD : g.B w ⊆ g.D w := subset_closure.trans (g.nested w).2.2.2.1
  have hj := (Rows.first hv).mono_right hu
  intro I _ _ L hL u hpos
  filter_upwards [g.inner_digits r hν hS ha hl hn ht he hi hw hreg] with
    k ⟨htD,htC,htV,htU,htZ,hex⟩
  intro b hb d hd T i j
  refine Clamp.Inner.Magnetic.rimCoefficient r hj
    (fun n => Finset.Subset.refl (Aₛ n)) (sites_mono hC hAC t alignedPose)
    (sites_mono hB hCB t alignedPose) hd b hL hb htZ i j hpos T ?_
  exact Clamp.Inner.Magnetic.coefficient_limit r hν hS ha hl hn ht he hi hj
    hA hC hB hD hAC hCB hBD (g.inner_separated w) k htZ
    (g.C_open w) ((g.D_open w).sdiff (g.A_closed w)) htD htC htV htU hex b hL hb i j

include r hν hS ha hl hn hu hv ht he hi hw hreg in
set_option maxHeartbeats 1100000 in
theorem Collar.compression (hK : K.Nonempty) (ho : IsOpen E)
    (hsep : ∀ X ∈ compacts E, X vac = 0 → X = 0) (hm : Magnetic.Cover locals E M)
    (hR : IsCompact R) (hDR : Disjoint (closure (g.D w)) R)
    {X : Ultra.Space V Wave.Layer →L[ℂ] Ultra.Space V Wave.Layer}
    (hX : Supported V t K X) (hY : Supported V t R Y) (hmethod : Grid.Method realize t R) :
    Local realize M Y X := by
  have hD := g.D_window w
  have hA := g.A_window w
  have hB := g.B_window w
  have hAB : g.A w ⊆ g.B w :=
    ((subset_closure.trans (g.nested w).2.1).trans subset_closure).trans
      ((g.nested w).2.2.1.trans interior_subset)
  have hq := sites_mono hB hAB t alignedPose
  have haway := hY.away hD (by rwa [hR.isClosed.closure_eq])
  have href := g.reference r hν hS ha hl hn hu hv ht he hi hw hreg hK ho hsep hm hR hDR hY hmethod
  obtain ⟨P,_,⟨Z,hZ,rfl⟩,hP⟩ := hX
  have hz : Wave.On V (Rows.patch Aₛ) Z := by
    refine hZ.mono ?_ (Rows.patch_fit hv _)
    filter_upwards [hP] with p hp
    apply Equator.Plane.block_mono le_rfl
    intro x hx
    exact (Loop.Time.Lower.Surface.fixed_test (t := t) hA p.1 p.2.1 x).mpr
      (interior_subset ((g.nested w).1 (hp x hx)))
  refine Magnetic.local_of_coefficients r hν hS ha hl hn hu hv ht he hi hB hD
    (g.D_open w) (g.nested w).2.2.2.1 ho (g.nested w).2.2.2.2 hsep hm
    (g.tracks r hν hS ha hl hn ht he hi hw hreg (.inl 0)) hq
    (fun _ h => haway.commute hD h) ?_
    (g.coefficients r hν hS ha hl hn hu hv ht he hi hw hreg hq) hz
  filter_upwards [href] with k ⟨_,hk⟩ using hk

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Grid.Parameter
end
