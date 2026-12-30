module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Narrow.Couple
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.ReadingLaw

/-! The slab sends the vacuum to the reading and its adjoint
sends that reading to its square. These two vectors suffice for
the conditional variance identity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Narrow

open Critical Filter MeasureTheory StatisticalMechanics.PhaseDiagram
open Equator.Plane.Bridge (Config)
open Length (Band)
open StatisticalMechanics (shift)
open Equator.Loop.Time Equator.Loop.Time.Light
open Light.Ultra (sections operator vector act)
open Recovery.Plane (space face)
open Recovery.Plane.Hole (Reading)
open Recovery.Plane.Embedding (realVector)
open Recovery.Plane.Sheet (Strip mul mul_ae)
open Recovery.Plane.Sheet.Mirror.Time (project)
open Recovery.Separation.Transfer (Square)
open Selection.Letter.Packet.Field.Plane (zeroRecord zeroRecord_le)
open Surface.Plane (Whole unitVector timeTranslate timeTranslate_ae)
open Surface.Plane.Arm (pull row_limit)
open Equator.Rigid.Special.Axis.Probe (measurable_value)
open Light.Recover (pullback pullback_inner dagger)
open Light.Plane (nested nested_le)
open Surface (state)
open Surface.Plane (Hilbert realize observe toWhole)
open Surface.Plane.Arm (ReadingLaw)
open Equator.Contact.Outer.Multiply.Magnetic (op)
open scoped ComplexInnerProductSpace
open scoped Topology

variable {K : Set ℂ}

section Row

variable (β : Band) {a : ℕ → Spacing}

local notation "ν" => XY.freeState β
local notation "τ" => ProbabilityMeasure.toMeasure (XY.freeState β)

private theorem shifted_unit (w : ℕ) :
    ⇑(timeTranslate β w (unitVector β).val) =ᵐ[τ] fun _ => 1 := by
  refine (timeTranslate_ae β _ _).trans ?_
  exact (Surface.Plane.shift_preserves β _).quasiMeasurePreserving.ae_eq_comp
    (UniqueCFT.Entropy.Planar.vacuum_ae face τ)

private theorem first (A : Strip a K) (n : ℕ) :
    ∃ v : Lp ℂ 2 τ, (⇑v =ᵐ[τ] fun σ => (A.F n σ : ℂ)) ∧
      row β A n (unitVector β) = project v := by
  refine ⟨mul τ (A.F n) (A.measurable n) (A.bound n)
    (timeTranslate β (A.w n) (unitVector β).val),?_,rfl⟩
  filter_upwards [mul_ae τ (A.F n) (A.measurable n) (A.bound n)
    (timeTranslate β (A.w n) (unitVector β).val),shifted_unit β (A.w n)] with σ h₁ h₂
  rw [h₁,h₂,mul_one]

private theorem second (A : Strip a K) (d : Reading) (n : ℕ) :
    ∃ v : Lp ℂ 2 τ, (⇑v =ᵐ[τ] fun σ =>
      ((A.F n (shift (back A n) σ) * d.value (shift (back A n) σ) : ℝ) : ℂ)) ∧
      (star (row β A n)) (d.lattice ν) = project v := by
  let u := mul τ (A.F n) (A.measurable n) (A.bound n) (d.lattice ν).val
  have he : ⇑u =ᵐ[τ] fun σ => ((A.F n σ * d.value σ : ℝ) : ℂ) := by
    filter_upwards [mul_ae τ (A.F n) (A.measurable n) (A.bound n)
      (d.lattice ν).val,d.lattice_ae ν] with σ h₁ h₂
    dsimp only [u]
    rw [h₁,h₂,Complex.ofReal_mul]
  refine ⟨timeTranslate β (-(A.w n:ℤ)) u,?_,?_⟩
  · exact (timeTranslate_ae β _ u).trans
      ((Surface.Plane.shift_preserves β _).quasiMeasurePreserving.ae_eq_comp he)
  rw [ContinuousLinearMap.star_eq_adjoint,row,slab_adjoint_apply]
  rfl

end Row

section Pull

variable {H E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private theorem pull_apply (J : H →ₗᵢ[ℂ] E) (T : E →L[ℂ] E) {x y : H}
    (he : T (J x) = J y) : pullback J T x = y := by
  apply ext_inner_left ℂ
  intro v
  rw [pullback_inner,he,J.inner_map_map]

end Pull

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {b : ℕ → Band} {μ : FieldLaw 2} {π : ℕ → Ξ → Config} {G : Ξ → Field 2}
    {S : LatticeFamily} {a z : ℕ → Spacing}
    (r : Realization ρ b μ π G (fun i => Recovery.Strong.Mesh.field S (fun _ => z i) (a i)))
    (hS : IsRawField S) (h : Reheat.Realization S b a z μ)
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {W : Ultrafilter (ℕ × ℕ)} (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    {t : ℕ → ℝ} (ht : Tendsto t U atTop)

local notation "V" => nested U W
local notation "hv" => nested_le U hW
local notation "H" => Hilbert b hv ht
local notation "Ω" => Surface.Plane.origin b hv ht
local notation "P" => realize b hv ht
local notation "J" => toWhole b hW ht

variable {I : space μ →ₗᵢ[ℂ] Hilbert b (nested_le U hW) ht} (l : ReadingLaw ρ b μ π G (nested_le U hW) ht I)

omit [IsProbabilityMeasure ρ] in
include l in
private theorem to_whole (x : space μ) (d : ℕ → Reading) {X : Field 2 → ℝ}
    (hx : ⇑x.val =ᵐ[μ.toMeasure] fun ω => (X ω : ℂ))
    (hd : Tendsto (fun n => ∫ ξ, ((d n).value (π n ξ) - X (G ξ))^2 ∂ρ) U (𝓝 0)) :
    J (I x) = vector U (Surface.Plane.Arm.row b d) := by
  apply (Surface.Plane.embed b hv).injective
  rw [Surface.Plane.embed_toWhole, ← Surface.Plane.Arm.row_vector (b := b) hv,
    l.represented_along d x hx hd]

set_option maxHeartbeats 1100000 in
include r hS h hu l in
theorem variance (A : Strip a K) (d : ℕ → Reading) (x : Lp ℝ 2 μ.toMeasure)
    (hx : x ∈ lpMeas ℝ ℝ zeroRecord 2 μ.toMeasure)
    (hb : ∀ᵐ ω ∂μ.toMeasure, |x ω| ≤ 1)
    (hA : Square ρ (fun n => A.F n ∘ π n) (⇑x ∘ G))
    (hd : Square ρ (fun n => (d n).value ∘ π n) (⇑x ∘ G))
    {T : Ultra.operators Wave.Layer}
    (hc : Commute (insertion b hW ht A) (observe b hv ht T)) :
    let Z := operator V T
    let e := vector V (state b)
    ⟪op V d e,Z (op V d e)⟫ = ⟪op V (fun n => (d n).sq) e,Z e⟫ := by
  let y := realVector x hx
  have hy : ⇑y.val =ᵐ[μ.toMeasure] fun ω => (x ω : ℂ) := Complex.ofRealCLM.coeFn_compLp' x
  let hm := square_mem x hb
  let x' := hm.toLp _
  have hx' : x' ∈ lpMeas ℝ ℝ zeroRecord 2 μ.toMeasure := by
    have h₁ := mem_lpMeas_iff_aestronglyMeasurable.mp hx
    exact mem_lpMeas_iff_aestronglyMeasurable.mpr
      ((h₁.mul h₁).congr hm.coeFn_toLp.symm)
  let y' := realVector x' hx'
  have hy' : ⇑y'.val =ᵐ[μ.toMeasure] fun ω => ((x ω * x ω : ℝ) : ℂ) :=
    (Complex.ofRealCLM.coeFn_compLp' x').trans
      (hm.coeFn_toLp.mono (fun _ he => congrArg Complex.ofReal he))
  let d' n := (d n).sq
  have hd' := sq_limit r d x hb hd
  have hu₁ := to_whole hW ht l y d hy (hd.limit.mono_left hu)
  have hu₂ := to_whole hW ht l y' d' hy' (hd'.mono_left hu)
  let L := insertion b hW ht A
  have h₁ : L Ω = I y := by
    dsimp only [L,insertion]
    apply pull_apply
    rw [hu₁,Surface.Plane.toWhole_origin,Ultra.operator_vector]
    choose v hv₀ he using fun n => first (b n) A n
    exact vector_of_projection r hu d y hy hd.limit _ v hA.limit hv₀ he
  have h₂ : star L (I y) = I y' := by
    dsimp only [L,insertion]
    rw [← Recover.pullback_star]
    apply pull_apply
    have he : operator U (dagger (rows b A)) = star (operator U (rows b A)) :=
      Ultra.operator_adjoint U (.of_forall fun _ => rfl)
    rw [hu₁,hu₂,← he,Ultra.operator_vector]
    choose v hv₀ he' using fun n => second (b n) A (d n) n
    exact vector_of_projection r hu d' y' hy' hd' _ v
      (F := fun n σ => A.F n (shift (back A n) σ) * (d n).value (shift (back A n) σ))
      (displaced_product r A d x hb hA hd hS h) hv₀ he'
  have hc' : observe b hv ht T (I y) = L (observe b hv ht T Ω) := by
    rw [← h₁]
    exact congrArg (fun M : H →L[ℂ] H => M Ω) hc.eq.symm
  dsimp only
  rw [l.represented_along d y hy (hd.limit.mono_left hu),
    l.represented_along d' y' hy' (hd'.mono_left hu),← Surface.Plane.realize_origin b hv ht,
    ← pullback_inner P (operator V T) (I y) (I y),← pullback_inner P (operator V T) (I y') Ω,
    Surface.Plane.realize_observe,hc',
    ← ContinuousLinearMap.adjoint_inner_left,← ContinuousLinearMap.star_eq_adjoint,h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Narrow
end
