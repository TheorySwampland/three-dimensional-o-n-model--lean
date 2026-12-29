module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Energy.Profile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Frequency.Section
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Frequency.Signed
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Frequency.Powers

/-! # Ultraproduct limits of signed insertions with centered heat intervals -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Frequency

open Filter Complex Ultra
open scoped Topology InnerProductSpace

variable {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℂ (E i)] [∀ i, CompleteSpace (E i)] [∀ i, FiniteDimensional ℂ (E i)]
  {V : Ultrafilter ι} (A : ∀ i, E i →L[ℂ] E i) (hp : ∀ i, (A i).IsPositive)
  (hn : ∀ i, ‖A i‖ ≤ 1) {r : ι → ℝ} (hr : ∀ i, 0 < r i) (hr' : Tendsto r V atTop)

include hr'
private theorem centered_term_limit {s κ : ℝ} (hs : 0 < s) (X Y : operators E)
    (u v : sections E) (odd : Bool) :
    let H := (Energy.motion A hp hn hr).evolution V ((s : ℂ) * I)
    Tendsto (fun i =>
      ⟪u.val i, (A i ^ Energy.ticks (r i) s * X.val i *
        Polynomial.aeval (A i) (test odd (order κ (r i))) * Y.val i *
        A i ^ Energy.ticks (r i) s) (v.val i)⟫_ℂ) V
      (𝓝 ⟪H (vector V u), operator V X
        (operator V (filters A hp hn r odd κ) (operator V Y (H (vector V v))))⟫_ℂ) := by
  let P := powers A hn r s
  let F := filters A hp hn r odd κ
  dsimp only
  rw [Energy.motion_power A hp hn hr hr' hs (X := P) (fun i => rfl)]
  have h := matrix_element V X (act P u) (act F (act Y (act P v)))
  simp only [act_apply, ← operator_vector] at h
  refine h.congr fun i => ?_
  let L := Energy.ticks (r i) s
  let w := X.val i (F.val i (Y.val i ((A i ^ L) (v.val i))))
  change ⟪(A i ^ L) (u.val i), w⟫_ℂ = ⟪u.val i, (A i ^ L) w⟫_ℂ
  rw [← ContinuousLinearMap.adjoint_inner_left (A i ^ L) w (u.val i),
    ← ContinuousLinearMap.star_eq_adjoint (A i ^ L),
    star_pow, show star (A i) = A i from (hp i).isSelfAdjoint]

/-- Both orders of a centered signed insertion converge to their corresponding
ultraproduct matrix coefficients between two vectors evolved at positive heat time. -/
theorem centered_limit {s κ : ℝ} (hs : 0 < s) (X Y : operators E)
    (u v : sections E) (odd : Bool) :
    let H := (Energy.motion A hp hn hr).evolution V ((s : ℂ) * I)
    Tendsto (fun i => ⟪u.val i, centered (A i) (X.val i) (Y.val i) odd
      (order κ (r i)) (Energy.ticks (r i) s) (v.val i)⟫_ℂ) V
      (𝓝 (⟪H (vector V u), operator V X
        (operator V (filters A hp hn r odd κ) (operator V Y (H (vector V v))))⟫_ℂ -
        phase odd * ⟪H (vector V u), operator V Y
          (operator V (filters A hp hn r odd κ) (operator V X (H (vector V v))))⟫_ℂ)) := by
  have hXY := centered_term_limit A hp hn hr hr' (κ := κ) hs X Y u v odd
  have hYX := centered_term_limit A hp hn hr hr' (κ := κ) hs Y X u v odd
  refine (hXY.sub (hYX.const_mul (phase odd))).congr fun i => ?_
  simp only [centered, sub_apply, smul_apply, inner_sub_right, inner_smul_right]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Frequency
end
