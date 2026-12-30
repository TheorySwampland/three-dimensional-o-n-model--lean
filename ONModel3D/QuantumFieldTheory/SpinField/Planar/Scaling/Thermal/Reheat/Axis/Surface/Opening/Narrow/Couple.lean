module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Narrow.Side
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Row
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Row
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Action.Along
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Word.Digit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Multiplier

/-! Identify the limit of a projected thermal row by comparison
with a finite digit reading on the same coupling. The displaced
product of a slab and such a reading converges to the square. -/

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
open Surface.Plane.Arm (lifted_limit)
open Recovery.Plane.Arm (product_limit)
open Recovery (location)
open Selection.Letter.Packet.Field.Annulus (move_zero)
open scoped Topology

private theorem contract {β : Band} (v : Lp ℂ 2 (XY.freeState β).toMeasure) (y : Whole β) :
    dist (project v) y ≤ dist v y.val := by
  let E := lpMeas ℂ ℂ face 2 (XY.freeState β).toMeasure
  have h := E.norm_orthogonalProjectionOnto_apply_le (v - y.val)
  rw [map_sub, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self] at h
  rw [dist_eq_norm,dist_eq_norm]
  exact h

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {b : ℕ → Band} {μ : FieldLaw 2} {π : ℕ → Ξ → Config} {G : Ξ → Field 2}
    {S : LatticeFamily} {a z : ℕ → Spacing}
    (r : Realization ρ b μ π G (fun i => Recovery.Strong.Mesh.field S (fun _ => z i) (a i)))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)

omit [IsProbabilityMeasure ρ] in
include r hu in
theorem vector_of_projection
    (d : ℕ → Reading) (x : space μ) {X : Field 2 → ℝ}
    (hx : ⇑x.val =ᵐ[μ.toMeasure] fun ω => (X ω : ℂ))
    (hd : Tendsto (fun n => ∫ ξ, ((d n).value (π n ξ) - X (G ξ))^2 ∂ρ) atTop (𝓝 0))
    (u : sections (Surface.Plane.family b)) (v : ∀ n, Lp ℂ 2 (XY.freeState (b n)).toMeasure)
    {F : ℕ → Config → ℝ}
    (hF : Tendsto (fun n => ∫ ξ, (F n (π n ξ) - X (G ξ))^2 ∂ρ) atTop (𝓝 0))
    (hv : ∀ n, ⇑(v n) =ᵐ[(XY.freeState (b n)).toMeasure] fun σ => (F n σ : ℂ))
    (huv : ∀ n, u.val n = project (v n)) :
    vector U u = vector U (Surface.Plane.Arm.row b d) := by
  let y := Surface.Plane.Arm.row b d
  have ht : Tendsto (fun n => pull (r.mesh n) (v n)) U (𝓝 (pull r.field x.val)) := by
    refine lifted_limit (X := fun n => F n ∘ π n) (Y := X ∘ G) ?_ ?_ (hF.mono_left hu)
    · intro n
      exact (Lp.coeFn_compMeasurePreserving _ (r.mesh n)).trans
        ((r.mesh n).quasiMeasurePreserving.ae_eq_comp (hv n))
    exact (Lp.coeFn_compMeasurePreserving _ r.field).trans
      (r.field.quasiMeasurePreserving.ae_eq_comp hx)
  have hh := ht.dist (row_limit r d x hx (hd.mono_left hu))
  rw [dist_self] at hh
  rw [← sub_eq_zero,← map_sub,← norm_eq_zero]
  refine tendsto_nhds_unique (Ultra.norm_vector U (u-y))
    (squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hh)
  change ‖u.val n - y.val n‖ ≤ dist (pull (r.mesh n) (v n)) (pull (r.mesh n) (y.val n).val)
  rw [huv,← dist_eq_norm,(pull (r.mesh n)).dist_map]
  exact contract _ _

variable {K : Set ℂ} (A : Strip a K)
    (d : ℕ → Reading) (x : Lp ℝ 2 μ.toMeasure)
    (hb : ∀ᵐ ω ∂μ.toMeasure, |x ω| ≤ 1)
    (hA : Square ρ (fun n => A.F n ∘ π n) (⇑x ∘ G))
    (hd : Square ρ (fun n => (d n).value ∘ π n) (⇑x ∘ G))

private theorem mem_product (n : ℕ) :
    MemLp (fun σ => A.F n σ * (d n).value σ) 2 (XY.freeState (b n)).toMeasure := by
  apply MemLp.of_bound ((A.measurable n).mul (measurable_value (d n))).aestronglyMeasurable 1
  refine .of_forall fun σ => ?_
  rw [Real.norm_eq_abs,Pi.mul_apply,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) ((d n).le_one _)).trans (A.bound n σ)

include hb in
theorem square_mem : MemLp (fun ω => x ω * x ω) 2 μ.toMeasure := by
  apply MemLp.of_bound ((Lp.stronglyMeasurable x).mul (Lp.stronglyMeasurable x)).aestronglyMeasurable 1
  filter_upwards [hb] with ω hω
  rw [Real.norm_eq_abs,Pi.mul_apply,abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) hω).trans hω

omit [IsProbabilityMeasure ρ] in
include r hb hd in
theorem sq_limit :
    Tendsto (fun n => ∫ ξ, ((d n).sq.value (π n ξ) - x (G ξ) * x (G ξ))^2 ∂ρ)
      atTop (𝓝 0) := by
  simpa only [Reading.value_sq,pow_two,Function.comp_apply] using
    product_limit hd.limit hd.limit hd.varying hd.varying hd.fixed hd.fixed
      (fun n _ => (d n).le_one _) (r.field.quasiMeasurePreserving.ae hb)

def back (n : ℕ) : Site := Pi.single (0:Fin 3) (-(A.w n:ℤ))

include r hb hA hd in
theorem displaced_product (hS : IsRawField S) (h : Reheat.Realization S b a z μ) :
    Tendsto (fun n => ∫ ξ, (A.F n (shift (back A n) (π n ξ)) *
      (d n).value (shift (back A n) (π n ξ)) - x (G ξ) * x (G ξ))^2 ∂ρ) atTop (𝓝 0) := by
  let F (n : ℕ) (σ : Config) := A.F n σ * (d n).value σ
  have ht : Square ρ (fun n => F n ∘ π n) ((fun ω => x ω * x ω) ∘ G) :=
    ⟨(square_mem x hb).comp_measurePreserving r.field,
      fun n => (mem_product (b := b) A d n).comp_measurePreserving (r.mesh n),
      product_limit hA.limit hd.limit hA.varying hd.varying hA.fixed hd.fixed
        (fun n _ => A.bound n _) (r.field.quasiMeasurePreserving.ae hb)⟩
  have hp : Tendsto (fun n => location (a n) (back A n)) atTop (𝓝 0) := by
    apply tendsto_pi_nhds.mpr
    intro j
    change Tendsto (fun n => (a n).val * ((back A n j : ℤ) : ℝ)) atTop (𝓝 0)
    by_cases hj : j = 0
    · subst j
      simpa only [back,Pi.single_eq_same,Int.cast_neg,Int.cast_natCast,mul_neg,neg_zero,mul_comm]
        using A.height.neg
    simp [back,Pi.single_eq_of_ne hj]
  simpa only [move_zero,F] using
    (Surface.Plane.translate_square r hS h hp (mem_product (b := b) A d) (square_mem x hb) ht).limit

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Narrow
end
