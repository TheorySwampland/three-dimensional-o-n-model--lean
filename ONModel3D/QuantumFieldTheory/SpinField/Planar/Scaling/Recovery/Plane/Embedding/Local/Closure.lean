module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Embedding.Local.Distance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Reading.Action
import Mathlib.Tactic.Linarith

/-! Approximations on bounded physical windows place magnetic
vectors in the closed sector generated from the physical vacuum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Embedding.Local

open Critical Scaling Strong Filter MeasureTheory
open Scaling.Equator.Loop.Time
open Light.Ultra (vector)
open NonGaussian (betaChi)
open UniqueCFT.Entropy
open Hole (Reading)
open scoped Topology

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ}
variable [IsProbabilityMeasure ρ] {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {μ : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure μ π G (fun n => Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)
    {V : Ultrafilter Light.Index} (hv : (V : Filter Light.Index) ≤ Light.mesh U)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)

theorem member (x : space μ) {X : Field 2 → ℝ} (hx : ⇑x.val =ᵐ[μ.toMeasure] fun ω => (X ω : ℂ))
    (h : ∀ ε > (0:ℝ), ∃ (A : ℕ → Finset Sweep.Site) (b : ℕ → Reading),
      (∀ i, ∀ j ∈ (b i).s, j.1 ∈ A i) ∧
      Light.Plane.Framed V t (fun i _ => A i) ∧
      ∀ᶠ n in atTop, (∫ ξ, ((b n).value (π n ξ) - X (G ξ))^2 ∂ρ) ≤ ε) :
    magnetic r hν hS ha hl hn hu hv ht he x ∈
      Light.Plane.physical hν hv (ht.mono_left hu) := by
  let A := (Light.Plane.clock hν t).regular V
  let y := magnetic r hν hS ha hl hn hu hv ht he x
  apply (Light.Plane.physical_closed hν hv (ht.mono_left hu)).closure_subset
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨P,b,hs,hp,hb⟩ := h _ (half_pos (sq_pos_of_pos hε))
  let u := vector V (Reading.waveSeq b)
  have hd : dist u y.val ^ 2 ≤ ε^2 / 2 :=
    le_of_tendsto (distance r hν hS ha hl hn hu hv b x hx) (hb.filter_mono hu)
  have hv' : dist u y.val < ε :=
    lt_of_pow_lt_pow_left₀ 2 hε.le (hd.trans_lt (half_lt_self (sq_pos_of_pos hε)))
  refine ⟨A.orthogonalProjectionOnto u,
    Reading.waveSeq_project_mem_physical b P hν hv (ht.mono_left hu) hs hp,?_⟩
  change dist y (A.orthogonalProjectionOnto u) < ε
  rw [dist_comm,dist_eq_norm]
  have hb' := A.norm_orthogonalProjectionOnto_apply_le (u - y.val)
  rw [map_sub,Submodule.orthogonalProjectionOnto_mem_subspace_eq_self] at hb'
  rw [dist_eq_norm] at hv'
  exact hb'.trans_lt hv'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Embedding.Local
end
