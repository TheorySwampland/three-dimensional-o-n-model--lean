module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Embedding.Forward
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Move
import UniqueCFT.Entropy.Kosaki.GermComplex
import Mathlib.Tactic.Linarith

/-! The continuum Markov property composes positive time shifts with the zero-plane projection. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Sequence

open Critical Filter MeasureTheory NonGaussian QFTInfra.Foundation
open Recovery.Plane (space planeSpace futureSpace project future past stationary separation)
open Recovery.Plane.Embedding (pull translation)
open Recovery.Strong.Magnetic (info)
open Selection.Letter.Packet.Field.Plane (zeroRecord normal thickness)
open Selection.Letter.Packet.Field.Annulus (move move_info move_add move_zero)
open UniqueCFT.Entropy.Kosaki
open scoped ComplexInnerProductSpace Topology

variable {μ : FieldLaw 2} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {S : LatticeFamily} {a : ℕ → Spacing} {z : Spacing → Spacing}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (ha : Vanishing a)
    (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))

def timePull (s : ℝ) : Lp ℂ 2 μ.toMeasure →ₗᵢ[ℂ] Lp ℂ 2 μ.toMeasure :=
  pull (stationary hν hS ha hl (Pi.single 0 s))

theorem timePull_apply (s : ℝ) (v : Lp ℂ 2 μ.toMeasure) :
    ⇑(timePull hν hS ha hl s v) =ᵐ[μ.toMeasure] fun ω => v (move (Pi.single 0 s) ω) :=
  Lp.coeFn_compMeasurePreserving v (stationary hν hS ha hl _)

private theorem timePull_cancel (s : ℝ) (v : Lp ℂ 2 μ.toMeasure) :
    timePull hν hS ha hl s (timePull hν hS ha hl (-s) v) = v := by
  have hs := stationary hν hS ha hl (Pi.single 0 s)
  apply Lp.ext
  filter_upwards [timePull_apply hν hS ha hl s (timePull hν hS ha hl (-s) v),
    hs.quasiMeasurePreserving.ae_eq_comp (timePull_apply hν hS ha hl (-s) v)] with ω hw hv
  refine hw.trans (hv.trans ?_)
  change v (move (Pi.single 0 (-s)) (move (Pi.single 0 s) ω)) = v ω
  rw [move_add, ← Pi.single_add, neg_add_cancel, Pi.single_zero, move_zero]

private theorem timePull_past {s : ℝ} (hs : 0 < s) (u : space μ) :
    timePull hν hS ha hl (-s) u.val ∈ lpMeas ℂ ℂ (info past) 2 μ.toMeasure := by
  have ht : Tendsto thickness atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨n,hn'⟩ := (ht.eventually_lt_const hs).exists
  let W := Selection.Letter.Packet.Field.Plane.Projection.strip normal 0 (thickness n)
  have hW : zeroRecord ≤ info W := iInf_le _ n
  obtain ⟨U,hU,hu⟩ := mem_lpMeas_iff_aestronglyMeasurable.mp u.property
  have hm : Measurable[info past] (U ∘ move (Pi.single 0 (-s))) := by
    refine (hU.measurable.mono hW le_rfl).comp (move_info (Pi.single 0 (-s)) fun y hy => ?_)
    have h := hy.2
    change (y - (Pi.single 0 (-s) : Point 2)) 0 < 0 + thickness n at h
    rw [Pi.sub_apply, Pi.single_eq_same] at h
    change y 0 < 0
    linarith only [h,hn']
  refine mem_lpMeas_iff_aestronglyMeasurable.mpr ⟨_,hm.stronglyMeasurable,?_⟩
  exact (timePull_apply hν hS ha hl (-s) u.val).trans
    ((stationary hν hS ha hl (Pi.single 0 (-s))).quasiMeasurePreserving.ae_eq_comp hu)

include hν hS ha hl hn in
private theorem cross_inner {u v : Lp ℂ 2 μ.toMeasure}
    (hu : u ∈ lpMeas ℂ ℂ (info past) 2 μ.toMeasure) (hv : v ∈ futureSpace μ) :
    ⟪u,v⟫ = ⟪u,(project μ v).val⟫ := by
  let L := planeSpace μ
  have hPair (x : Lp ℝ 2 μ.toMeasure) (hx : x ∈ lpMeas ℝ ℝ (info past) 2 μ.toMeasure)
      (y : Lp ℝ 2 μ.toMeasure) (hy : y ∈ lpMeas ℝ ℝ (info future) 2 μ.toMeasure) :
      ⟪complexVector x,complexVector y⟫ =
        ⟪L.starProjection (complexVector x),L.starProjection (complexVector y)⟫ := by
    unfold L
    rw [complexVector_project,complexVector_project,complexVector_inner,complexVector_inner]
    exact congrArg Complex.ofReal ((real_inner_comm y x).trans
      ((separation hν hS ha hl hn y hy x hx).trans (real_inner_comm _ _)))
  have h : ⟪u,v⟫ = ⟪L.starProjection u,L.starProjection v⟫ := by
    rw [← complexVector_parts u, ← complexVector_parts v]
    simp only [map_add,map_smul,inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,
      hPair _ (realPart_mem hu) _ (realPart_mem hv),hPair _ (realPart_mem hu) _ (imagPart_mem hv),
      hPair _ (imagPart_mem hu) _ (realPart_mem hv),hPair _ (imagPart_mem hu) _ (imagPart_mem hv)]
  rw [h]
  change ⟪L.starProjection u,L.starProjection v⟫ = ⟪u,L.starProjection v⟫
  rw [Submodule.inner_starProjection_left_eq_right,
    L.starProjection_eq_self_iff.mpr (L.starProjection_apply_mem v)]

include hn in
theorem project_timePull {s : ℝ} (hs : 0 < s) {v : Lp ℂ 2 μ.toMeasure}
    (hv : v ∈ futureSpace μ) :
    project μ (timePull hν hS ha hl s v) =
      translation hν hS ha hl (Pi.single 0 s) (project μ v) := by
  apply ext_inner_left ℂ
  intro u
  have he (x : Lp ℂ 2 μ.toMeasure) :
      ⟪u.val,timePull hν hS ha hl s x⟫ = ⟪timePull hν hS ha hl (-s) u.val,x⟫ := by
    have h := (timePull hν hS ha hl s).inner_map_map (timePull hν hS ha hl (-s) u.val) x
    rwa [timePull_cancel hν hS ha hl s] at h
  change ⟪u,(planeSpace μ).orthogonalProjectionOnto (timePull hν hS ha hl s v)⟫ =
    ⟪u,(planeSpace μ).orthogonalProjectionOnto (timePull hν hS ha hl s (project μ v).val)⟫
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left,he,he]
  exact cross_inner hν hS ha hl hn (timePull_past hν hS ha hl hs u) hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Sequence
end
