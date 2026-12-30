module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Genuine

/-! Compression of a finite reading onto the genuine plane equals
the weak reading formed on the inner volume and digit ultrafilter.
A strictly positive heat gap lifts this identity to vectors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Length (Band)
open scoped Topology InnerProductSpace

open Ultra Complex
open scoped ComplexConjugate
open Light.Plane (nested nested_le tendsto_nested count Framed)

namespace Edge

variable (b : ℕ → Band) (W : Ultrafilter (ℕ × ℕ))
  (X : Ultra.operators Wave.Layer)

/-- The genuine reading in each row is the weak limit on the whole plane. -/
def genuine : Ultra.operators (family b) :=
  ⟨fun i => rowWeak (b i) W i X, ⟨X.property.choose,
    fun i => rowWeak_norm (b i) W i X (.of_forall fun q => X.property.choose_spec (i, q))⟩⟩

theorem genuine_apply (i : ℕ) : (genuine b W X).val i = rowWeak (b i) W i X := rfl

theorem genuine_bound {K : ℝ} (hK : ∀ p, ‖X.val p‖ ≤ K) (i : ℕ) :
    ‖(genuine b W X).val i‖ ≤ K :=
  rowWeak_norm (b i) W i X (.of_forall fun q => hK (i, q))

end Edge

variable (b : ℕ → Band) {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)

set_option maxHeartbeats 800000 in
/-- Compressing the ambient operator to the genuine whole-plane ultraproduct
gives the operator of the row weak limits. -/
theorem genuine_pullback (X : operators Wave.Layer) :
    Recover.pullback (embed b (nested_le U hW)) (operator (nested U W) X) =
      operator U (Edge.genuine b W X) := by
  let V := nested U W
  let J := embed b (nested_le U hW)
  let G := Edge.genuine b W X
  apply operator_ext U
  intro y
  apply (dense_vector U).eq_of_inner_right ℂ
  intro x
  change ⟪vector U x, Recover.pullback J (operator V X) (vector U y)⟫_ℂ =
    ⟪vector U x, operator U G (vector U y)⟫_ℂ
  rw [Recover.pullback_inner]
  have hJ (z : sections (family b)) : J (vector U z) = vector V (push b z) :=
    embed_vector b (nested_le U hW) z
  rw [hJ x, hJ y]
  have hmic := matrix_element V X (push b x) (push b y)
  simp only [push_apply] at hmic
  have hwhole : Tendsto (fun p : Index => ⟪restrict (b p.1) p (x.val p.1),
      X.val p (restrict (b p.1) p (y.val p.1))⟫_ℂ) V
      (𝓝 ⟪vector U x, operator U G (vector U y)⟫_ℂ) := by
    refine tendsto_nested (.of_forall fun i => ?_) (matrix_element U G x y)
    exact Edge.rowWeak_inner (b i) W i X (x.val i) (y.val i)
  exact tendsto_nhds_unique hmic hwhole

variable {t : ℕ → ℝ} (ht : Tendsto t U atTop)

set_option maxHeartbeats 1000000 in
theorem toWhole_observe_heat {s : ℝ} (hs : 0 < s) {P : Light.Patch}
    {X : operators Wave.Layer} (hP : Framed (nested U W) t P) (hX : Wave.On (nested U W) P X)
    (x : Hilbert b (nested_le U hW) ht) :
    toWhole b hW ht (time b (nested_le U hW) ht ((s : ℂ) * I)
      (observe b (nested_le U hW) ht X x)) =
      operator U (wholePower b (count t s))
        (operator U (Edge.genuine b W X) (toWhole b hW ht x)) := by
  let V := nested U W
  let hv : (V : Filter Index) ≤ mesh U := nested_le U hW
  let J := embed b hv
  let z : ℂ := (s : ℂ) * I
  let F := (clock b t).evolution V z
  let A := operator U (wholePower b (count t s))
  let B := operator V X
  let C := operator U (Edge.genuine b W X)
  let x₀ := toWhole b hW ht x
  let y₀ := toWhole b hW ht (time b hv ht z (observe b hv ht X x))
  have hz : 0 ≤ z.im := by simpa [z] using hs.le
  have hF : F.adjoint = F := by
    change star F = F
    simpa only [F, z, map_mul, conj_ofReal, conj_I, mul_neg, neg_neg] using
      ((clock b t).evolution_star V hz).symm
  have hJ (u : Ultra.Space U (family b)) : F (J u) = J (A u) :=
    clock_embed b hv ht hs u
  have hA (u v : Ultra.Space U (family b)) : ⟪A u, v⟫_ℂ = ⟪u, A v⟫_ℂ := by
    calc
      _ = ⟪J (A u), J v⟫_ℂ := (J.inner_map_map _ _).symm
      _ = ⟪F (J u), J v⟫_ℂ := by rw [hJ]
      _ = ⟪J u, F (J v)⟫_ℂ := by
        simpa only [hF] using F.adjoint_inner_left (J v) (J u)
      _ = _ := by rw [hJ, J.inner_map_map]
  have hy : F (B (J x₀)) = J y₀ := by
    change (clock b t).evolution V z (operator V X (embed b hv (toWhole b hW ht x))) =
      embed b hv (toWhole b hW ht (time b hv ht z (observe b hv ht X x)))
    rw [embed_toWhole, embed_toWhole]
    exact (heat_observe b hv ht hP hX (by simpa [z] using hs : 0 < z.im) x).symm
  have hp : Recover.pullback J B = C := genuine_pullback b hW X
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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane
end
