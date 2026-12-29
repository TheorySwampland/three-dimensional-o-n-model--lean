module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Embedding.Forward
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Embedding.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Clock
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Ultra.Norm
import Mathlib.Tactic.Ring

/-! Exact intertwining of the magnetic Euclidean time transfer and
the positive physical heat flow. Each positive time is taken after
the mesh has been refined. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Embedding

open Critical Scaling Filter MeasureTheory Strong
open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time
open Scaling.Equator.Loop.Time.Light.Ultra (sections vector inner_vector)
open scoped Topology ComplexInnerProductSpace

variable {Ξ : Type*} [MeasurableSpace Ξ]
    {ρ : Measure Ξ} [IsProbabilityMeasure ρ] {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {μ : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure μ π G (fun n => Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))

open Light.Ultra (norm_vector operator operator_vector)
open Light.Plane (forward step step_norm wholePower count clock)

variable {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {V : Ultrafilter Light.Index} (hv : (V : Filter Light.Index) ≤ Light.mesh U)

include hu in
omit [IsProbabilityMeasure ρ] in
theorem equal_vector {u v : sections (Light.Plane.family ν)} {x : Lp ℂ 2 μ.toMeasure}
    (hu' : Tendsto (fun n => insert (r.mesh n) face_le (u.val n)) atTop (𝓝 (pull r.field x)))
    (hv' : Tendsto (fun n => insert (r.mesh n) face_le (v.val n)) atTop (𝓝 (pull r.field x))) :
    vector U u = vector U v := by
  have ht := hu'.dist hv'
  rw [dist_self] at ht
  apply sub_eq_zero.mp
  rw [← map_sub,← norm_eq_zero]
  refine tendsto_nhds_unique (norm_vector U (u-v)) ((ht.mono_left hu).congr fun n => ?_)
  rw [(insert (r.mesh n) face_le).dist_map,dist_eq_norm]
  rfl

theorem duration {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun n => (a n).val * ((2 * count t s n : ℕ) : ℝ)) atTop (𝓝 s) := by
  refine ((Light.Energy.tick_limit hs).comp
    ((Real.tendsto_exp_atTop.comp ht).atTop_div_const zero_lt_two)).congr fun n => ?_
  simp only [Function.comp_apply,he,Nat.cast_mul,Nat.cast_ofNat,count,div_eq_mul_inv]
  ring

include hn in
theorem transfer {m : ℕ → ℕ} {s : ℝ}
    (hs : Tendsto (fun n => (a n).val * ((2*m n : ℕ) : ℝ)) atTop (𝓝 s))
    (x : space μ) :
    operator U (wholePower (step hν) (step_norm hν) m) (whole r hν hS ha hl hn hu x) =
      whole r hν hS ha hl hn hu (translation hν hS ha hl (Pi.single 0 s) x) := by
  rw [whole_apply,operator_vector,whole_apply]
  refine equal_vector r hu ?_ (lattice_limit r hν hS ha hl hn _)
  refine (forward_limit r hν hS ha hl hn (m := fun n => 2*m n) hs x).congr fun n => ?_
  change insert (r.mesh n) face_le ((forward hν ^ (2*m n)) ((lattice r x).val n)) =
    insert (r.mesh n) face_le ((step hν ^ m n) ((lattice r x).val n))
  rw [step,← sq,← pow_mul]

theorem heat {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)
    {s : ℝ} (hs : 0 < s) (x : space μ) :
    (clock hν t).evolution V ((s:ℂ)*Complex.I) (physical r hν hS ha hl hn hu hv x) =
      physical r hν hS ha hl hn hu hv (translation hν hS ha hl (Pi.single 0 s) x) := by
  change (clock hν t).evolution V ((s:ℂ)*Complex.I) (Light.Plane.embed hν hv
      (whole r hν hS ha hl hn hu x)) =
    Light.Plane.embed hν hv (whole r hν hS ha hl hn hu (translation hν hS ha hl (Pi.single 0 s) x))
  rw [Light.Plane.clock_embed hν hv (ht.mono_left hu) hs,transfer r hν hS ha hl hn hu (duration ht he hs)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Embedding
end
