module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Word.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Word.Readings

/-! The strong external vector may be fixed before taking the limit
of the two mixed readings. Both inner vacuum words have bounded norms. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe

open Critical Critical.Interaction Collision Filter MeasureTheory NonGaussian Margin
open Critical.Vacuum (moment)
open QFTInfra.WightmanAxiom
open Recovery.Plane (Realization space vacuum)
open Equator.Loop.Time
open scoped Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem fixed_left {x y : ℕ → E} {u : E} {a : ℂ} {b : ℝ}
    (hx : Tendsto x atTop (𝓝 u)) (hy : Tendsto (fun n => ‖y n‖) atTop (𝓝 b))
    (hp : Tendsto (fun n => ⟪x n,y n⟫_ℂ) atTop (𝓝 a)) :
    Tendsto (fun n => ⟪u,y n⟫_ℂ) atTop (𝓝 a) := by
  have h := (tendsto_iff_norm_sub_tendsto_zero.mp hx).mul hy
  rw [zero_mul] at h
  apply tendsto_of_tendsto_of_dist hp
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) h
  rw [dist_eq_norm_sub,← inner_sub_left]
  exact norm_inner_le_norm (𝕜 := ℂ) (x n - u) (y n)

theorem fixed_right {x y : ℕ → E} {u : E} {a : ℂ} {b : ℝ}
    (hx : Tendsto x atTop (𝓝 u)) (hy : Tendsto (fun n => ‖y n‖) atTop (𝓝 b))
    (hp : Tendsto (fun n => ⟪y n,x n⟫_ℂ) atTop (𝓝 a)) :
    Tendsto (fun n => ⟪y n,u⟫_ℂ) atTop (𝓝 a) := by
  have h := hy.mul (tendsto_iff_norm_sub_tendsto_zero.mp hx)
  rw [mul_zero] at h
  apply tendsto_of_tendsto_of_dist hp
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) h
  rw [dist_eq_norm_sub,← inner_sub_right]
  exact norm_inner_le_norm (𝕜 := ℂ) (y n) (x n - u)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter Light.Index}

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {Q : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {p : RealTest} {z : Spacing → Spacing} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure Q π G (fun n => Recovery.Strong.Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hu : (U : Filter ℕ) ≤ atTop) (hv : (V : Filter Light.Index) ≤ Light.mesh U)
    (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)


variable {M : MomentFamily 2} {W : JointDistribution 2 (Fin 2)} {q : ℝ}
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hM : Reconstructs Q M W)
    (hq : 1 < q) (h₂ : q < 2) (hy : 0 < line Q 1)
    (hd : ∀ x > (0:ℝ), line Q x ≤ line Q 1 * x ^ (-q))
    (T : Traces hM.1)

local notation "C" => clock r hν hS ha hl hn hu hv ht he
local notation "H" => physical_clock r hν hS ha hl hn hu hv ht he

include hp hQ hq h₂ hy hd

theorem Traces.pair_limit (j : space Q →ₗᵢ[ℂ] E) (w : List Letter) (b : Letter) {x : E}
    (hx : Tendsto (fun n => j (T.pulse H b (level_pos n) (vacuum Q))) atTop (𝓝 x)) :
    Tendsto (fun n => (⟪x,j (T.product H n w (vacuum Q))⟫_ℂ,
      ⟪j (T.product H n w.reverse (vacuum Q)),x⟫_ℂ)) atTop
      (𝓝 (moment W (b.entry :: w.map Letter.entry),
        moment W (w.map Letter.entry ++ [b.entry]))) := by
  have hnorm (u : List Letter) :=
    T.product_norm_limit r hν hS ha hl hn hu hv ht he hp hQ hM hq h₂ hy hd u
  have hlim (u : List Letter) :=
    T.product_limit r hν hS ha hl hn hu hv ht he hp hQ hM hq h₂ hy hd u
  have hbound (u : List Letter) :
      Tendsto (fun n => ‖j (T.product H n u (vacuum Q))‖) atTop
        (𝓝 (Real.sqrt (moment W ((u.reverse ++ u).map Letter.entry)).re)) := by
    simpa only [j.norm_map] using hnorm u
  refine Tendsto.prodMk_nhds (fixed_left hx (hbound w) ?_) (fixed_right hx (hbound w.reverse) ?_)
  · have ht := hlim (b :: w)
    rw [List.map_cons] at ht
    refine ht.congr fun n => ?_
    rw [j.inner_map_map,T.product_cons,mul_apply_eq_comp]
    exact (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
      (T.pulse_self H b (level_pos n))).apply_clm _ _ |>.symm
  have ht := hlim (w ++ [b])
  rw [List.map_append,List.map_cons,List.map_nil] at ht
  refine ht.congr fun n => ?_
  rw [j.inner_map_map,T.product_append,← T.product_star,ContinuousLinearMap.star_eq_adjoint,
    mul_apply_eq_comp,ContinuousLinearMap.adjoint_inner_left]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe
