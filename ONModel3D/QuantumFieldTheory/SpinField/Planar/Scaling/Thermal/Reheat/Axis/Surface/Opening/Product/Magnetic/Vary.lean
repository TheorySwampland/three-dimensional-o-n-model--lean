module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Magnetic.Vector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Rows.Magnetic.Vary.Table
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Rows.Magnetic.Reading
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Row

/-! A diagonal reading may depend on all mesh cutoffs. Once its
finite alphabet fits the selected digits, restriction intertwines
its action with the corresponding reading on the whole plane. -/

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
open Recovery.Plane (space project)
open Recovery.Plane.Hole (Reading)
open Recovery.Plane.Footprint (completed patchGerm)
open Recovery.Plane.Local (rectangle)
open Recovery.Separation.Transfer (Square)
open Recovery.Strong.Mesh (field)
open Scaling.Selection.Letter.Packet.Field.Plane (zeroRecord zeroRecord_le)
open UniqueCFT.Entropy.Kosaki (complexVector complexVector_mem)
open Equator.Plane (Bit)
open Equator.Contact.Outer.Multiply.Rows
open Surface.Plane (selected selected_subset selected_limit unitVector restrict_cut)
open Surface.Plane.Arm (lattice_cut pull lifted_limit row_limit row_vector row)
open scoped Topology

local notation "Pattern" => UniqueCFT.Entropy.Pattern

private theorem varying_step (β : Band) (D : ℕ → Finset Bit)
    (f : ∀ p : Index, Pattern (D p.1) → ℝ) (hb : ∀ p w, |f p w| ≤ 1)
    {p : Index} (hp : D p.1 ⊆ selected β p) :
    (varying D f hb).family.val p (Surface.Plane.restrict β p (unitVector β)) =
      Surface.Plane.restrict β p ((varyingReading D f hb p).lattice (XY.freeState β)) := by
  let d := varyingReading D f hb p
  have hs : d.s ⊆ Patch.total p := hp.trans (selected_subset β p)
  have he : (varying D f hb).family.val p = Reading.rowMultiplier (fun _ => d) p := by
    rw [(varying D f hb).family_apply (hp.trans (selected_subset β p)),varying,
      onRegion_diagonal',Reading.rowMultiplier]
    simp only [Reading.wave,dite_eq_left hs]
    rfl
  rw [he,restrict_cut β (fun _ => d) p hp,lattice_cut]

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


private theorem equal_vectors (V : Ultrafilter Index) (X Y : Ultra.sections Wave.Layer)
    {d : Index → ℝ} (hd : Tendsto d V (𝓝 0))
    (h : ∀ᶠ p in V, ‖X.val p - Y.val p‖ ≤ d p) :
    Ultra.vector V X = Ultra.vector V Y := by
  apply sub_eq_zero.mp
  rw [← map_sub,← norm_eq_zero]
  have h₀ : Tendsto (fun p => ‖X.val p - Y.val p‖) V (𝓝 0) :=
    squeeze_zero' (.of_forall fun _ => norm_nonneg _) h hd
  exact tendsto_nhds_unique (Ultra.norm_vector V (X-Y)) h₀

private theorem varying_error (β : Band) (D : ℕ → Finset Bit)
    (f : ∀ p : Index, Pattern (D p.1) → ℝ) (hb : ∀ p w, |f p w| ≤ 1)
    (p : Index) (hp : D p.1 ⊆ selected β p) (y : Surface.Plane.Whole β) :
    ‖(varying D f hb).family.val p (Surface.Plane.restrict β p (unitVector β)) -
      Surface.Plane.restrict β p y‖ ≤
      ‖((varyingReading D f hb p).lattice (XY.freeState β)).val - y.val‖ := by
  rw [varying_step β D f hb hp,← map_sub]
  exact ((Surface.Plane.restrict β p).le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (Surface.Plane.restrict_bound β p))

include hv in
private theorem selected_event (β : ℕ → Band) (D : ℕ → Finset Bit) :
    ∀ᶠ p in V, D p.1 ⊆ selected (β p.1) p := by
  apply Eventually.filter_mono hv
  apply eventually_mesh.mpr
  refine .of_forall fun i => ?_
  have hs := (selected_limit (β i) (pure i)).eventually (eventually_ge_atTop (D i))
  rw [eventually_mesh,eventually_pure] at hs
  filter_upwards [hs] with n hn
  filter_upwards [hn] with m hm
  exact hm

private theorem vacuum_push (β : ℕ → Band) (p : Index) :
    (Surface.Plane.push β (Surface.Plane.vacuum β)).val p =
      Surface.Plane.restrict (β p.1) p (unitVector (β p.1)) := rfl

set_option maxHeartbeats 350000 in
private theorem varying_at (D : ℕ → Finset Bit) (β : ℕ → Band)
    (f : ∀ p : Index, Pattern (D p.1) → ℝ) (hb : ∀ p w, |f p w| ≤ 1)
    (Y : Ultra.sections (Surface.Plane.family β)) (p : Index)
    (hp : D p.1 ⊆ selected (β p.1) p) :
    ‖(Ultra.act (varying D f hb).family (Surface.Plane.push β (Surface.Plane.vacuum β))).val p -
      (Surface.Plane.push β Y).val p‖ ≤
      ‖((varyingReading D f hb p).lattice (XY.freeState (β p.1))).val - (Y.val p.1).val‖ := by
  rw [Ultra.act_apply,vacuum_push,Surface.Plane.push_apply]
  exact varying_error (β p.1) D f hb p hp (Y.val p.1)

include hv in
set_option maxHeartbeats 350000 in
private theorem push_state (β : ℕ → Band) :
    Ultra.vector V (Surface.Plane.push β (Surface.Plane.vacuum β)) = Ultra.vector V (Surface.state β) :=
  (Surface.Plane.embed_vector β hv (Surface.Plane.vacuum β)).symm.trans
    (Surface.Plane.embed_vacuum β hv)

include hv in
set_option maxHeartbeats 350000 in
private theorem push_reading (β : ℕ → Band) (d : ℕ → Reading) :
    op V d (Ultra.vector V (Surface.state β)) =
      Ultra.vector V (Surface.Plane.push β (Surface.Plane.Arm.row β d)) :=
  (row_vector (b := β) hv d).trans (Surface.Plane.embed_vector β hv (Surface.Plane.Arm.row β d))

include hv in
set_option maxHeartbeats 700000 in
private theorem varying_compare (D : ℕ → Finset Bit)
    (f : ∀ p : Index, Pattern (D p.1) → ℝ) (hb : ∀ p w, |f p w| ≤ 1)
    (d : ℕ → Reading)
    (hd : Tendsto (fun p : Index =>
      ‖((varyingReading D f hb p).lattice (XY.freeState (β p.1))).val -
        ((Surface.Plane.Arm.row β d).val p.1).val‖) V (𝓝 0)) :
    (varying D f hb).read V (Ultra.vector V (Surface.state β)) =
      op V d (Ultra.vector V (Surface.state β)) := by
  let Y := Surface.Plane.Arm.row β d
  let X := Surface.Plane.push β (Surface.Plane.vacuum β)
  have hX := push_state hv β
  have hY := push_reading hv β d
  have h : Ultra.vector V (Ultra.act (varying D f hb).family X) =
      Ultra.vector V (Surface.Plane.push β Y) :=
    equal_vectors V (Ultra.act (varying D f hb).family X) (Surface.Plane.push β Y) hd ((selected_event hv β D).mono (varying_at D β f hb Y))
  exact (congrArg ((varying D f hb).read V) hX.symm).trans
    ((Ultra.operator_vector V (varying D f hb).family X).trans (h.trans hY.symm))

omit [IsProbabilityMeasure ρ] in
set_option maxHeartbeats 600000 in
private theorem varying_limit (D : ℕ → Finset Bit)
    (f : ∀ p : Index, Pattern (D p.1) → ℝ) (hb : ∀ p w, |f p w| ≤ 1)
    {x : Lp ℝ 2 μ.toMeasure} (v : space μ)
    (hvx : ⇑v.val =ᵐ[μ.toMeasure] fun φ => (x φ : ℂ))
    (hlimit : Tendsto (fun p => ∫ ξ, (f p (Entry.observe (D p.1) (π p.1 ξ)) - x (g ξ))^2 ∂ρ) V
      (𝓝 0)) :
    Tendsto (fun p : Index => pull (r.mesh p.1)
      ((varyingReading D f hb p).lattice (XY.freeState (β p.1))).val) V
      (𝓝 (pull r.field v.val)) := by
  refine lifted_limit (X := fun p : Index => f p ∘ Entry.observe (D p.1) ∘ π p.1)
    (Y := ⇑x ∘ g) ?_ ?_ hlimit
  · intro p
    exact (Lp.coeFn_compMeasurePreserving _ (r.mesh p.1)).trans
      ((r.mesh p.1).quasiMeasurePreserving.ae_eq_comp
        ((varyingReading D f hb p).lattice_ae (XY.freeState (β p.1))))
  exact (Lp.coeFn_compMeasurePreserving _ r.field).trans
    (r.field.quasiMeasurePreserving.ae_eq_comp hvx)

set_option maxHeartbeats 700000 in
theorem varying_realize (D : ℕ → Finset Bit)
    (f : ∀ p : Index, Pattern (D p.1) → ℝ) (hb : ∀ p w, |f p w| ≤ 1)
    {x : Lp ℝ 2 μ.toMeasure} (hx : x ∈ lpMeas ℝ ℝ zeroRecord 2 μ.toMeasure)
    (hx₁ : ∀ᵐ ω ∂μ.toMeasure, |x ω| ≤ 1)
    (hlimit : Tendsto (fun p => ∫ ξ, (f p (Entry.observe (D p.1) (π p.1 ξ)) - x (g ξ))^2 ∂ρ) V
      (𝓝 0)) :
    (varying D f hb).read V (Ultra.vector V (Surface.state β)) =
      Surface.Plane.realize β hv (ht.mono_left hu)
        (magneticPoint (j r hS hR hu hv ht he) x) := by
  obtain ⟨d,hd⟩ := Opening.reading r hS hR x hx hx₁
  let v := project μ (complexVector x)
  have hvx : ⇑v.val =ᵐ[μ.toMeasure] fun φ => (x φ : ℂ) := by
    have hv₀ : v.val = complexVector x :=
      Submodule.starProjection_eq_self_iff.mpr (complexVector_mem hx)
    rw [hv₀]
    exact Complex.ofRealCLM.coeFn_compLp' x
  have hd' := hd.limit.mono_left hu
  have h₁ := varying_limit r D f hb v hvx hlimit
  have h₂ := (row_limit r d v hvx hd').comp (first hv)
  have hdist := h₁.dist h₂
  rw [dist_self] at hdist
  refine Eq.trans (varying_compare hv D f hb d ?_)
    ((j_law r hS hR hu hv ht he).represented_along d v hvx hd')
  refine hdist.congr fun p => ?_
  exact ((pull (r.mesh p.1)).dist_map _ _).trans (dist_eq_norm _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Product.Magnetic
end
