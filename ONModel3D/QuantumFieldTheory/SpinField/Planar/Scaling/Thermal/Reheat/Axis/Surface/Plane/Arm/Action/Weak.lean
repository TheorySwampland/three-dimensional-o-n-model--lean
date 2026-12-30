module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Action.Weak.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Footprint.Zero
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Footprint.Approximation.Dense
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Contact.Weak
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Pull

/-! An exterior sequence of uniformly bounded row readings has a
magnetic weak limit on the transported footprint. Its matrix elements
on the magnetic image use the same physical ultrafilter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Action

open Critical Filter MeasureTheory
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Equator.Contact.Outer.Multiply
open Length (Band)
open Recovery.Plane (space vacuum)
open Recovery.Plane.Hole (Reading)
open UniqueCFT.Entropy
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ]
    {U : Ultrafilter ℕ} {V : Ultrafilter Index} {t : ℕ → ℝ}

open Selection.Letter.Packet.Field.Plane (zeroRecord zeroRecord_le)
open Recovery.Plane.Embedding (realVector)
open Recovery.Separation.Transfer (Square)
open Recovery.Strong
open StatisticalMechanics.PhaseDiagram
open Recovery.Plane

open Recovery.Plane.Arm.Action (pullReading pullReading_ae ext_unit)
open UniqueCFT.Entropy.Kosaki (complexVector complexVector_inner)
open scoped InnerProductSpace

variable {ρ : Measure Ξ} [IsProbabilityMeasure ρ] {β : ℕ → Band}
    {μ : FieldLaw 2} {π : ℕ → Ξ → Config} {G : Ξ → Field 2}
    {S : LatticeFamily} {z a : ℕ → Spacing}
    (r : Surface.Realization ρ β μ π G (fun n => Mesh.field S (fun _ => z n) (a n)))
    (hS : IsRawField S) (hβ : Reheat.Realization S β a z μ)
    (hu : (U : Filter ℕ) ≤ atTop)
    {hv : (V : Filter Index) ≤ mesh U} {ht : Tendsto t U atTop}
    {J : space μ →ₗᵢ[ℂ] Hilbert β hv ht}
    (l : Link ρ β μ π G hv ht J)

omit [IsProbabilityMeasure ρ] in
private theorem insert_reading (b : ℕ → Reading) (i : ℕ) :
    pull (r.mesh i) ((row β b).val i).val =
      complexVector (pullReading (r.mesh i) (b i)) := by
  let f := pullReading (r.mesh i) (b i)
  let u := ((row β b).val i).val
  apply Lp.ext
  exact ((Lp.coeFn_compMeasurePreserving u (r.mesh i)).trans
    ((r.mesh i).quasiMeasurePreserving.ae_eq_comp ((b i).lattice_ae (XY.freeState (β i))))).trans
    (((Complex.ofRealCLM.coeFn_compLp' f).trans
    ((pullReading_ae (r.mesh i) (b i)).mono fun ξ h => congrArg Complex.ofReal h)).symm)

local notation "P" => realize β hv ht
local notation "w" => Ultra.vector V (state β)

include r hS hβ hu l in
private theorem weak_inner_real (b : ℕ → Reading) {x : Lp ℝ 2 μ.toMeasure}
    (hx : x ∈ lpMeas ℝ ℝ zeroRecord 2 μ.toMeasure)
    (hw : ∀ y : Lp ℝ 2 μ.toMeasure,
      Tendsto (fun i => inner ℝ (Transport.embed r.field y) (pullReading (r.mesh i) (b i)))
        U (𝓝 (inner ℝ y x)))
    (y : Lp ℝ 2 μ.toMeasure) (hy : y ∈ lpMeas ℝ ℝ zeroRecord 2 μ.toMeasure)
    (hb : ∀ᵐ ω ∂μ.toMeasure, |y ω| ≤ 1) :
    ⟪P (J (realVector y hy)),Magnetic.op V b w⟫_ℂ = ⟪realVector y hy, realVector x hx⟫_ℂ := by
  obtain ⟨d,hd⟩ := Opening.reading r hS hβ y hy hb
  have hy' : ⇑(realVector y hy).val =ᵐ[μ.toMeasure] fun ω => (y ω : ℂ) :=
    Complex.ofRealCLM.coeFn_compLp' y
  have hv' := l.represented_along d _ hy' (hd.limit.mono_left hu)
  let X (i : ℕ) := pull (r.mesh i) ((row β d).val i).val
  let Y (i : ℕ) := pull (r.mesh i) ((row β b).val i).val
  let c := pull r.field (realVector y hy).val
  have hs : Tendsto X U (𝓝 c) := row_limit r d _ hy' (hd.limit.mono_left hu)
  have hY (i : ℕ) : ‖Y i‖ ≤ 1 := by
    change ‖pull (r.mesh i) ((b i).lattice (XY.freeState (β i))).val‖ ≤ 1
    rw [LinearIsometry.norm_map]
    exact (b i).norm_lattice_le_one _
  have he : Tendsto (fun i => ⟪X i - c, Y i⟫_ℂ) U (𝓝 (0 : ℂ)) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_)
      (tendsto_iff_norm_sub_tendsto_zero.mp hs)
    exact (norm_inner_le_norm _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (hY i))
  have hc : Tendsto (fun i => ⟪c, Y i⟫_ℂ) U (𝓝 ⟪realVector y hy, realVector x hx⟫_ℂ) := by
    change Tendsto (fun i => ⟪Recovery.Plane.Embedding.pull r.field (complexVector y), Y i⟫_ℂ)
      U (𝓝 ⟪complexVector y, complexVector x⟫_ℂ)
    have hY' (i : ℕ) : Y i = complexVector (pullReading (r.mesh i) (b i)) :=
      insert_reading r b i
    simp only [Recovery.Plane.Embedding.pull_complexVector, hY', complexVector_inner]
    exact (Complex.continuous_ofReal.tendsto _).comp (hw y)
  have hpair : Tendsto (fun i => ⟪X i, Y i⟫_ℂ) U (𝓝 ⟪realVector y hy, realVector x hx⟫_ℂ) := by
    simpa only [inner_sub_left, sub_add_cancel, zero_add] using he.add hc
  rw [← hv',row_vector hv,row_vector hv,LinearIsometry.inner_map_map]
  apply tendsto_nhds_unique (Light.Ultra.inner_vector U _ _)
  refine hpair.congr fun i => ?_
  exact (pull (r.mesh i)).inner_map_map _ _

variable {Y : Set ℂ} (hY : Opening.Regular ρ β μ π G a Y)

include r hS hβ hu l hY in
theorem weak_record (b : ℕ → Reading)
    (hstay : ∀ᶠ i in U, ∀ k ∈ (b i).s, Contact.planePosition (a i) k.1 ∉ Y) :
    ∃ (x : Lp ℝ 2 μ.toMeasure) (hx : x ∈ lpMeas ℝ ℝ zeroRecord 2 μ.toMeasure),
      (x ∈ lpMeas ℝ ℝ (Footprint.J μ (closure Y)ᶜ) 2 μ.toMeasure) ∧
      (∀ᵐ ω ∂μ.toMeasure, |x ω| ≤ 1) ∧
      (∀ y : space μ, ⟪P (J y),Magnetic.op V b w⟫_ℂ = ⟪y,realVector x hx⟫_ℂ) ∧
      ∀ y : Lp ℝ 2 μ.toMeasure,
        Tendsto (fun i => inner ℝ (Transport.embed r.field y) (pullReading (r.mesh i) (b i)))
          U (𝓝 (inner ℝ y x)) := by
  let F (i : ℕ) := pullReading (r.mesh i) (b i)
  have hb (i : ℕ) : ∀ᵐ ξ ∂ρ, |F i ξ| ≤ 1 :=
    (pullReading_ae (r.mesh i) (b i)).mono fun ξ he => by
      change |pullReading (r.mesh i) (b i) ξ| ≤ 1
      rw [he, Function.comp_apply]
      exact (b i).le_one _
  have hn (i : ℕ) : ‖F i‖ ≤ 1 := by
    have h := Lp.norm_le_of_ae_bound (f := F i) zero_le_one
      ((hb i).mono fun ξ hξ => (Real.norm_eq_abs _).trans_le hξ)
    simpa [measureUnivNNReal] using h
  let D i := Transport.record ρ (Transport.pulled_le (r.mesh i) (hY.le i))
  have hf : ∀ᶠ i in U, F i ∈ D i := by
    filter_upwards [hstay] with i hi
    have he : F i = Hole.Pull.pull (r.mesh i) (b i) :=
      Lp.ext ((pullReading_ae (r.mesh i) (b i)).trans (Hole.Pull.pull_ae (r.mesh i) (b i)).symm)
    rw [he]
    exact Hole.Pull.pull_mem (r.mesh i) (b i) (Equator.Plane.place '' (Contact.planePosition (a i) ⁻¹' Yᶜ))
      fun k hk => ⟨k.1,hi k hk,rfl⟩
  obtain ⟨x,_,hw⟩ := Footprint.Exterior.Weak.extract
    (Transport.embed r.field) U D (.of_forall hn) hf
  have hx : x ∈ lpMeas ℝ ℝ (Footprint.J μ (closure Y)ᶜ) 2 μ.toMeasure :=
    Contact.weak («P» := Transport.record μ.toMeasure hY.limit)
      (Opening.germ_limit (J := ⟨_,hY.limit⟩) r hY)
      (k := id) (tendsto_id.mono_left hu) (.of_forall hn) hf hw
  have hx' : x ∈ lpMeas ℝ ℝ zeroRecord 2 μ.toMeasure :=
    mem_lpMeas_iff_aestronglyMeasurable.mpr
      (Footprint.Approximation.read_completed ((Lp.memLp x).integrable one_le_two) zeroRecord_le
        ((mem_lpMeas_iff_aestronglyMeasurable.mp hx).mono (Footprint.J_le_zeroRecord _ _)))
  refine ⟨x,hx',hx,Footprint.Exterior.bounded r.field zero_le_one (.of_forall hb) hw,?_,hw⟩
  intro y
  let A := (innerSL ℂ (Magnetic.op V b w)).comp ((P).comp J).toContinuousLinearMap
  let B := innerSL ℂ (realVector x hx')
  have he (u : Lp ℝ 2 μ.toMeasure) (hu' : u ∈ lpMeas ℝ ℝ zeroRecord 2 μ.toMeasure)
      (hb' : ∀ᵐ ω ∂μ.toMeasure, |u ω| ≤ 1) :
      A (realVector u hu') = B (realVector u hu') := by
    have hpair := weak_inner_real r hS hβ hu l b hx' hw u hu' hb'
    change ⟪Magnetic.op V b w,P (J (realVector u hu'))⟫_ℂ = ⟪realVector x hx',realVector u hu'⟫_ℂ
    rw [← inner_conj_symm (Magnetic.op V b w) _,hpair]
    exact inner_conj_symm (𝕜 := ℂ) (realVector x hx') (realVector u hu')
  have hy := ext_unit A B he y
  change ⟪Magnetic.op V b w,P (J y)⟫_ℂ = ⟪realVector x hx',y⟫_ℂ at hy
  rw [← inner_conj_symm (P (J y)) _,hy]
  exact inner_conj_symm (𝕜 := ℂ) y (realVector x hx')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Action
end
