module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Exterior.Rows
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Exhaust.Exterior.Observation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Groups.Factor.Cover
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Pull
import Mathlib.Analysis.Normed.Module.Basic

/-! Thermal tables outside an open hole give weak exterior
observations. After truncation their limits can be approximated
inside a bounded window avoiding any compact subset of the hole. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Exhaust

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Length (Band)
open scoped Topology

open Metric Set UniqueCFT.Entropy
open Equator.Contact.Outer.Multiply (rectangleRecord footprint_le_rectangle_join)
open Recovery.Plane.Footprint (exists_open_inside)
open Recovery.Plane.Footprint.Exterior.Remote (cut cut_bounded)
open UniqueCFT.Entropy.Kosaki (lpMeas_mono)
open Equator.Plane (place)
open Equator.Contact.Outer.Multiply (alignedPose)
open Recovery.Plane.Contact (planePosition)
open Opening.Exterior (observations truncate_rows localize_rows)
open Recovery.Plane.Footprint.Exterior.Grid (sites)
open Recovery.Plane.Hole (Reading)
open Recovery.Plane.Hole.Pull (distance_sq pull pull_ae pull_mem)
open Recovery.Plane.Transport (embed embedded)
open Recovery.Strong.Mesh (field)
open scoped Topology RealInnerProductSpace

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {β : ℕ → Band} {μ : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {z a : ℕ → Spacing}
    (r : Surface.Realization ρ β μ π G (fun i => field S (fun _ => z i) (a i)))
    (hS : IsRawField S) (hβ : Reheat.Realization S β a z μ)
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {t : ℕ → ℝ}

/-- A strong coupled limit of tables supported outside the hole is a weak
observation of the same original exterior site record. -/
theorem observations_of_exterior_tables (r : Surface.Realization ρ β μ π G (fun i => field S (fun _ => z i) (a i)))
    {h : Field 2 → ℝ} (hf : MemLp h 2 μ.toMeasure) {U : Ultrafilter ℕ}
    {Y : Set ℂ} (b : ℕ → Reading)
    (hstay : ∀ᶠ i in U, ∀ j ∈ (b i).s, planePosition (a i) j.1 ∉ Y)
    (hlim : Tendsto (fun i => ∫ ξ, ((b i).value (π i ξ) - h (G ξ))^2 ∂ρ) U (𝓝 0)) :
    hf.toLp h ∈ observations r U (fun i => sites (a i) Yᶜ) := by
  let f i := pull (r.mesh i) (b i)
  let X := embed r.field (hf.toLp h)
  have hd (i : ℕ) : dist (f i) X ^ 2 =
      ∫ ξ, ((b i).value (π i ξ) - h (G ξ))^2 ∂ρ :=
    distance_sq (pull_ae (r.mesh i) (b i)) (embedded r.field hf.coeFn_toLp)
  have hd₀ : Tendsto (fun i => dist (f i) X ^ 2) U (𝓝 0) :=
    hlim.congr fun i => (hd i).symm
  have ht : Tendsto f U (𝓝 X) := tendsto_iff_dist_tendsto_zero.mpr <| by
    simpa only [Real.sqrt_zero,Real.sqrt_sq dist_nonneg] using hd₀.sqrt
  have hb (i : ℕ) : ‖f i‖ ≤ 1 := by
    have h := Lp.norm_le_of_ae_bound (f := f i) zero_le_one
      ((pull_ae (r.mesh i) (b i)).mono fun ξ hξ => by
        rw [hξ,Function.comp_apply,Real.norm_eq_abs]
        exact (b i).le_one _)
    simpa [measureUnivNNReal] using h
  refine ⟨f,1,.of_forall hb,?_,fun y => ?_⟩
  · filter_upwards [hstay] with i hi
    exact pull_mem (r.mesh i) (b i) (sites (a i) Yᶜ) fun j hj => ⟨j.1,hi j hj,rfl⟩
  · rw [← (embed r.field).inner_map_map y (hf.toLp h)]
    exact tendsto_const_nhds.inner ht

include hS hβ hu in
private theorem window_of_cut {Y K : Set ℂ} (hY : IsOpen Y) (hK : IsCompact K) (hKY : K ⊆ Y)
    (m : ℕ) {y : Lp ℝ 2 μ.toMeasure}
    (hy : y ∈ observations r U (fun i => sites (a i) (cut Yᶜ m))) :
    ∃ D : Set ℂ, Sweep.Window D ∧ IsOpen D ∧ closure D ⊆ Kᶜ ∧
      y ∈ lpMeas ℝ ℝ (rectangleRecord μ D) 2 μ.toMeasure := by
  let A := cut Yᶜ m
  have hA : IsClosed A := hY.isClosed_compl.inter isClosed_closedBall
  have hAc : IsCompact A := isCompact_iff_isClosed_bounded.mpr ⟨hA,cut_bounded _ _⟩
  have hAK : A ⊆ Kᶜ := fun _ hx hk => hx.1 (hKY hk)
  obtain ⟨R,hR⟩ := isBounded_iff_forall_norm_le.mp hK.isBounded
  obtain ⟨p,hp⟩ := NormedSpace.exists_lt_norm ℝ ℂ R
  have hpK : p ∈ Kᶜ := fun h => (hp.not_ge (hR p h))
  have hsub : insert p A ⊆ Kᶜ := insert_subset hpK hAK
  obtain ⟨D,ho,hc,hAD,hDK⟩ :=
    exists_open_inside (hAc.insert p) hK.isClosed.isOpen_compl hsub
  have hD : Sweep.Window D := ⟨ho.measurableSet,hc.isBounded.subset subset_closure⟩
  have hne : (D ∪ D).Nonempty := ⟨p,Or.inl (hAD (mem_insert _ _))⟩
  have hfoot :=
    Opening.inside_le r hS hβ D (subset_closure
      (localize_rows r hS hβ hu (cut_bounded Yᶜ m) ho
        (show closure A ⊆ D by rw [hA.closure_eq]; exact (subset_insert _ _).trans hAD) hy))
  have hr := footprint_le_rectangle_join μ ho ho (show D ⊆ D ∪ D from subset_union_left) hne
  rw [sup_idem] at hr
  exact ⟨D,hD,ho,hDK,lpMeas_mono _ hr hfoot⟩

include hS hβ hu in
/-- Weak observations of the full exterior can be approximated by a
bounded exterior rectangle record while keeping a fixed compact hole. -/
theorem exterior_window {Y K : Set ℂ} (hY : IsOpen Y) (hK : IsCompact K) (hKY : K ⊆ Y)
    {x : Lp ℝ 2 μ.toMeasure} (hx : x ∈ observations r U (fun i => sites (a i) Yᶜ))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (D : Set ℂ) (y : Lp ℝ 2 μ.toMeasure), Sweep.Window D ∧ IsOpen D ∧ closure D ⊆ Kᶜ ∧
      y ∈ lpMeas ℝ ℝ (rectangleRecord μ D) 2 μ.toMeasure ∧ dist x y < ε := by
  let T := {y : Lp ℝ 2 μ.toMeasure | ∃ D : Set ℂ, Sweep.Window D ∧ IsOpen D ∧ closure D ⊆ Kᶜ ∧
    y ∈ lpMeas ℝ ℝ (rectangleRecord μ D) 2 μ.toMeasure}
  have ht : x ∈ closure T := truncate_rows r hS hβ hu Yᶜ
    (fun m _ hy => window_of_cut r hS hβ hu hY hK hKY m hy) hx
  obtain ⟨y,⟨D,hD,ho,hDK,hy⟩,hd⟩ := Metric.mem_closure_iff.mp ht ε hε
  exact ⟨D,y,hD,ho,hDK,hy,hd⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Exhaust
end
