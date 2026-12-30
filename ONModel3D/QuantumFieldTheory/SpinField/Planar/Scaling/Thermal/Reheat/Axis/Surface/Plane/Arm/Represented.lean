module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Fixed

/-! Bounded record sequences represent the same vectors as the
isometric restriction of the future map. Ordered heat words determine
the projection onto the magnetic sector. Equality of the norms removes
any component perpendicular to this sector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm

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

open StatisticalMechanics.PhaseDiagram
open Recovery.Strong
open Equator.Rigid.Special.Axis
open Scalar.Ambient
open Lift (Steps Cut)
open Ultra
open scoped InnerProductSpace

variable {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {Q : FieldLaw 2} {S : LatticeFamily} {b : ℕ → Band}
    {a z : ℕ → Spacing} {π : ℕ → Ξ → Config} {G : Ξ → Field 2}
    (r : Surface.Realization ρ b Q π G (fun n => Mesh.field S (fun _ => z n) (a n)))
    (hS : IsRawField S) (h : Reheat.Realization S b a z Q)
    (hu : (U : Filter ℕ) ≤ atTop) (hv : (V : Filter Index) ≤ mesh U)
    (ht : Tendsto t atTop atTop) (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)
    {M : MomentFamily 2} {hm : RepresentsMoments Q M}
    (T : Probe.Traces hm) {f : Cut → ℕ → Reading} (hf : Matched ρ π G t T f)

section

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    {C : ℂ → H →L[ℂ] H} {B : Cut → H →L[ℂ] H} {Ω : H}

private theorem represented_of_pair (P : H →ₗᵢ[ℂ] K) (u : K) (y : H)
    (hy : y ∈ Lift.cyclic C Ω B) (hu : ‖u‖ = ‖y‖)
    (hp : ∀ l : Steps, Lift.Positive l →
      ⟪u,P (Lift.act C B l Ω)⟫_ℂ = ⟪y,Lift.act C B l Ω⟫_ℂ) : u = P y := by
  let L := (innerSL ℂ u).comp P.toContinuousLinearMap - innerSL ℂ y
  have hker : Lift.cyclic C Ω B ≤ LinearMap.ker L.toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) L.isClosed_ker
    rintro _ ⟨l,hl,rfl⟩
    exact sub_eq_zero.mpr (hp l hl)
  have he : ⟪u,P y⟫_ℂ = ⟪y,y⟫_ℂ := sub_eq_zero.mp (hker hy)
  refine eq_of_norm_le_re_inner_eq_norm_sq (𝕜 := ℂ) ?_ ?_
  · rw [P.norm_map,hu]
  rw [he,inner_self_eq_norm_sq,P.norm_map]

end

local notation "τ" => ht.mono_left hu
local notation "H" => Hilbert b hv τ
local notation "Ω" => origin b hv τ
local notation "C" => time b hv τ
local notation "B" => signal b hv τ f

variable {hQ : Q ∈ Reheat.family S}
    {J : Lp ℂ 2 Q.toMeasure →L[ℂ] Hilbert b hv (ht.mono_left hu)}
    (R : Carrier.Represents hS hQ T (time b hv (ht.mono_left hu))
      (origin b hv (ht.mono_left hu)) (signal b hv (ht.mono_left hu) f) J)

local notation "ι" => j (S := S) (Q := Q) (M := M) (hm := hm) («H» := H) («C» := C)
  («B» := B) («Ω» := Ω) (hS := hS) (hQ := hQ) (T := T) (J := J) R

set_option maxHeartbeats 1200000 in
include r h he hf in
theorem reading_law : ReadingLaw ρ b Q π G hv τ ι := by
  refine ⟨R.unit,?_⟩
  intro d x X hx hd
  refine represented_of_pair («C» := C) («Ω» := Ω) («B» := B) (realize b hv τ) _ (ι x)
    (Carrier.Total.image R (support_future hS hQ x.property)) ?_ ?_
  · rw [LinearIsometry.norm_map]
    exact row_norm r hv d x hx hd
  intro l hl
  rw [realize_chain b hv τ hf.fits l hl,
    row_chain r hS h hu hv ht he T hf d x hx hd hQ l hl,
    ← R.exact_word hl,j_apply,
    R.gram (plane_le hS hQ T x.property) (Carrier.word_mem hS hQ T hl),
    fixed_complex R x]

set_option maxHeartbeats 950000 in
include r h he hf hS in
theorem exists_reading_law : ∃ I : space Q →ₗᵢ[ℂ] H, ReadingLaw ρ b Q π G hv τ I := by
  have hQ' : Q ∈ Reheat.family S := ⟨b,a,z,h⟩
  obtain ⟨J',R'⟩ := Carrier.represents hS hQ' (signal_wick r hS h hu hv ht he T hf)
  exact ⟨_,reading_law r hS h hu hv ht he T hf R'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm
end
