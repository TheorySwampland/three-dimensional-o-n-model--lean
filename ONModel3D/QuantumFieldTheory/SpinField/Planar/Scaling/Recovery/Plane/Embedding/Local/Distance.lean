module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Embedding.Regular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Embedding.Local.Digit
import Mathlib.Tactic.Linarith

/-! The coupled distance from a finite reading to a magnetic vector
has a limit along the physical ultrafilter. The finite sites need not
be chosen independently of the mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Embedding.Local

open Critical Scaling Strong Filter MeasureTheory
open Scaling.Equator.Loop.Time
open Light.Ultra (norm_vector vector)
open NonGaussian (betaChi)
open Hole (Reading)
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ}

private theorem cost {x y : Lp ℂ 2 ρ} {f g : Ξ → ℝ}
    (hf : ⇑x =ᵐ[ρ] fun ξ => (f ξ : ℂ)) (hg : ⇑y =ᵐ[ρ] fun ξ => (g ξ : ℂ)) :
    dist x y ^ 2 = ∫ ξ, (f ξ - g ξ)^2 ∂ρ := by
  rw [dist_eq_norm,← inner_self_eq_norm_sq (𝕜 := ℂ),L2.inner_def]
  simp_rw [inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_pow]
  change (∫ ξ, ((‖(x-y) ξ‖^2 : ℝ) : ℂ) ∂ρ).re = _
  rw [integral_complex_ofReal (f := fun ξ => ‖(x-y) ξ‖^2),Complex.ofReal_re]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub x y,hf,hg] with ξ he hx hy
  rw [he,Pi.sub_apply,hx,hy,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs]

variable [IsProbabilityMeasure ρ] {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {μ : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure μ π G (fun n => Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {V : Ultrafilter Light.Index} (hv : (V : Filter Light.Index) ≤ Light.mesh U)

theorem distance (b : ℕ → Reading) (x : space μ) {X : Field 2 → ℝ}
    (hx : ⇑x.val =ᵐ[μ.toMeasure] fun ω => (X ω : ℂ)) :
    Tendsto (fun n => ∫ ξ, ((b n).value (π n ξ) - X (G ξ))^2 ∂ρ) U
      (𝓝 (dist (vector V (Reading.waveSeq b)) (physical r hν hS ha hl hn hu hv x) ^ 2)) := by
  let B := Reading.latticeSeq ν b
  let L := lattice r x
  have ht := norm_vector U (B-L)
  have hb : ‖vector U (B-L)‖ = dist (vector U B) (vector U L) := by
    rw [dist_eq_norm,← map_sub]
  rw [hb] at ht
  have hs := (lattice_limit r hν hS ha hl hn x).mono_left hu
  have he : Tendsto (fun n => dist (insert (r.mesh n) face_le (B.val n))
      (insert (r.mesh n) face_le (L.val n))) U (𝓝 (dist (vector U B) (vector U L))) := by
    refine ht.congr fun n => ?_
    rw [(insert (r.mesh n) face_le).dist_map,dist_eq_norm]
    rfl
  have hc : Tendsto (fun n => dist (insert (r.mesh n) face_le (B.val n)) (pull r.field x.val))
      U (𝓝 (dist (vector U B) (vector U L))) := by
    apply tendsto_of_tendsto_of_dist he
    refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
      (tendsto_iff_dist_tendsto_zero.mp hs)
    rw [Real.dist_eq,abs_le]
    let y := insert (r.mesh n) face_le (B.val n)
    let z := insert (r.mesh n) face_le (L.val n)
    let p := pull r.field x.val
    change -dist z p ≤ dist y z - dist y p ∧ dist y z - dist y p ≤ dist z p
    constructor <;> linarith only [dist_triangle y z p,dist_triangle y p z,dist_comm p z]
  rw [← Reading.embed_latticeSeq hν hv]
  change Tendsto _ _ (𝓝 (dist (Light.Plane.embed hν hv (vector U B))
    (Light.Plane.embed hν hv (vector U L)) ^ 2))
  rw [(Light.Plane.embed hν hv).dist_map]
  refine (hc.pow 2).congr fun n => ?_
  refine cost (f := (b n).value ∘ π n) (g := X ∘ G) ?_ ?_
  · exact (Lp.coeFn_compMeasurePreserving _ (r.mesh n)).trans
      ((r.mesh n).quasiMeasurePreserving.ae_eq_comp ((b n).lattice_ae ν))
  exact (Lp.coeFn_compMeasurePreserving _ r.field).trans
    (r.field.quasiMeasurePreserving.ae_eq_comp hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Embedding.Local
end
