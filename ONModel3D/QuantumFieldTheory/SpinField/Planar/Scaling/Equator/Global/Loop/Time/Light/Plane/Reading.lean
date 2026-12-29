module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Genuine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Reading.Genuine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Recover.Pullback

/-! # Genuine whole-plane readings after positive heat evolution -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Plane

open Filter MeasureTheory Complex Ultra
open scoped Topology InnerProductSpace ComplexConjugate
open Equator.Plane.Bridge (Config)
open NonGaussian (betaChi)

variable {ν : ProbabilityMeasure Config} (hν : IsFreeBoundaryState betaChi ν)
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)

set_option maxHeartbeats 800000 in
/-- Compressing the ambient operator to the genuine whole-plane ultraproduct
gives the operator of the row weak limits. -/
theorem genuine_pullback (X : operators Wave.Layer) :
    Recover.pullback (embed hν (nested_le U hW)) (operator (nested U W) X) =
      operator U (Edge.genuine ν W X) := by
  let V := nested U W
  let J := embed hν (nested_le U hW)
  let G := Edge.genuine ν W X
  apply operator_ext U
  intro y
  apply (dense_vector U).eq_of_inner_right ℂ
  intro x
  change ⟪vector U x, Recover.pullback J (operator V X) (vector U y)⟫_ℂ =
    ⟪vector U x, operator U G (vector U y)⟫_ℂ
  rw [Recover.pullback_inner]
  have hJ (z : sections (family ν)) : J (vector U z) = vector V (push ν z) :=
    embed_vector hν (nested_le U hW) z
  rw [hJ x, hJ y]
  have hmic := matrix_element V X (push ν x) (push ν y)
  simp only [push_apply] at hmic
  have hwhole : Tendsto (fun p : Index => ⟪restrict ν p (x.val p.1),
      X.val p (restrict ν p (y.val p.1))⟫_ℂ) V
      (𝓝 ⟪vector U x, operator U G (vector U y)⟫_ℂ) := by
    refine tendsto_nested (.of_forall fun i => ?_) (matrix_element U G x y)
    exact Edge.rowWeak_inner ν W i X (x.val i) (y.val i)
  exact tendsto_nhds_unique hmic hwhole

variable {t : ℕ → ℝ} (ht : Tendsto t U atTop)

set_option maxHeartbeats 1000000 in
theorem toWhole_observe_heat {s : ℝ} (hs : 0 < s) {P : Patch}
    {X : operators Wave.Layer} (hP : Framed (nested U W) t P) (hX : Wave.On (nested U W) P X)
    (x : Hilbert hν (nested_le U hW) ht) :
    toWhole hν hW ht (time hν (nested_le U hW) ht ((s : ℂ) * I)
      (observe hν (nested_le U hW) ht X x)) =
      operator U (wholePower (step hν) (step_norm hν) (count t s))
        (operator U (Edge.genuine ν W X) (toWhole hν hW ht x)) := by
  let V := nested U W
  let hv : (V : Filter Index) ≤ mesh U := nested_le U hW
  let J := embed hν hv
  let z : ℂ := (s : ℂ) * I
  let F := (clock hν t).evolution V z
  let A := operator U (wholePower (step hν) (step_norm hν) (count t s))
  let B := operator V X
  let C := operator U (Edge.genuine ν W X)
  let x₀ := toWhole hν hW ht x
  let y₀ := toWhole hν hW ht (time hν hv ht z (observe hν hv ht X x))
  have hz : 0 ≤ z.im := by simpa [z] using hs.le
  have hF : F.adjoint = F := by
    change star F = F
    simpa only [F, z, map_mul, conj_ofReal, conj_I, mul_neg, neg_neg] using
      ((clock hν t).evolution_star V hz).symm
  have hJ (u : Ultra.Space U (family ν)) : F (J u) = J (A u) :=
    clock_embed hν hv ht hs u
  have hA (u v : Ultra.Space U (family ν)) : ⟪A u, v⟫_ℂ = ⟪u, A v⟫_ℂ := by
    calc
      _ = ⟪J (A u), J v⟫_ℂ := (J.inner_map_map _ _).symm
      _ = ⟪F (J u), J v⟫_ℂ := by rw [hJ]
      _ = ⟪J u, F (J v)⟫_ℂ := by
        simpa only [hF] using F.adjoint_inner_left (J v) (J u)
      _ = _ := by rw [hJ, J.inner_map_map]
  have hy : F (B (J x₀)) = J y₀ := by
    change (clock hν t).evolution V z (operator V X (embed hν hv (toWhole hν hW ht x))) =
      embed hν hv (toWhole hν hW ht (time hν hv ht z (observe hν hv ht X x)))
    rw [embed_toWhole, embed_toWhole]
    exact observe_heat hν hv ht hs X x hP hX
  have hp : Recover.pullback J B = C := genuine_pullback hν hW X
  change y₀ = A (C x₀)
  apply ext_inner_left ℂ
  intro u
  calc
    ⟪u, y₀⟫_ℂ = ⟪J u, J y₀⟫_ℂ := (J.inner_map_map u y₀).symm
    _ = ⟪J u, F (B (J x₀))⟫_ℂ := by rw [hy]
    _ = ⟪F (J u), B (J x₀)⟫_ℂ := by rw [← ContinuousLinearMap.adjoint_inner_left, hF]
    _ = ⟪J (A u), B (J x₀)⟫_ℂ := by rw [hJ]
    _ = ⟪A u, Recover.pullback J B x₀⟫_ℂ := (Recover.pullback_inner J B (A u) x₀).symm
    _ = ⟪u, A (C x₀)⟫_ℂ := by rw [hp, hA]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Plane
end
