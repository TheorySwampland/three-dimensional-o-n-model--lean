module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Cone.Physical.Clock

/-! Recover the pair of compressed readings from the signed tests.
Positive heat has dense range on the physical sector. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip

open Filter
open Equator.Loop.Time Equator.Loop.Time.Light
open Ultra Recover
open Length (Band)

open Complex
open Light.Plane (speed_pos speed_limit)
open Surface.Plane (Hilbert realize time clock inject transfer transfer_positive transfer_norm realize_time time_dense)
open scoped InnerProductSpace

variable {U : Ultrafilter ℕ} {V : Ultrafilter Index} {t : ℕ → ℝ}
    (b : ℕ → Band) (hv : (V : Filter Index) ≤ mesh U) (ht : Tendsto t U atTop)
    {X Y : operators Wave.Layer} {s : ℝ}

set_option maxHeartbeats 2000000 in
private theorem heat_identity (hs : 0 < s)
    (hc : ∀ᶠ p in V, Commute (X.val p) (Y.val p))
    (h : Tested b hv ht s X Y) (x y : Hilbert b hv ht) :
    let a := time b hv ht ((s:ℂ)*I) x
    let d := time b hv ht ((s:ℂ)*I) y
    let W := realize b hv ht
    let P := ((clock b t).regular V).starProjection
    ⟪W a,operator V X (operator V Y (W d))⟫_ℂ =
      ⟪W a,operator V X (P (operator V Y (W d)))⟫_ℂ ∧
    ⟪W a,operator V X (operator V Y (W d))⟫_ℂ =
      ⟪W a,operator V Y (P (operator V X (W d)))⟫_ℂ := by
  obtain ⟨u,v,hu,hv',hxy⟩ := h x y
  have hz : 0 ≤ ((s:ℂ)*I).im := by simpa using hs.le
  dsimp only
  rw [realize_time b hv ht hz,realize_time b hv ht hz,← hu,← hv']
  unfold clock
  exact Frequency.heat_pair (E := Wave.Layer) (fun p => transfer (b p.1) p)
    (fun p => transfer_positive (b p.1) p)
    (fun p => transfer_norm (b p.1) p)
    (speed_pos t) (speed_limit hv ht) (digits_atTop hv) hs X Y u v hc hxy

theorem tested_pair (hs : 0 < s) (hc : ∀ᶠ p in V, Commute (X.val p) (Y.val p))
    (h : Tested b hv ht s X Y) (x y : Hilbert b hv ht) :
    let W := realize b hv ht
    let J := inject b hv ht
    let B := (clock b t).compress V
    ⟪W x,operator V X (operator V Y (W y))⟫_ℂ =
      ⟪J x,B X (B Y (J y))⟫_ℂ ∧
    ⟪W x,operator V X (operator V Y (W y))⟫_ℂ =
      ⟪J x,B Y (B X (J y))⟫_ℂ := by
  let W := realize b hv ht
  let P := ((clock b t).regular V).starProjection
  have continuous_pair (A : Ultra.Space V Wave.Layer →L[ℂ] Ultra.Space V Wave.Layer) :
      Continuous (fun p : Hilbert b hv ht × Hilbert b hv ht => ⟪W p.1,A (W p.2)⟫_ℂ) := by
    exact (W.continuous.comp continuous_fst).inner
      (A.continuous.comp (W.continuous.comp continuous_snd))
  have h₀ := continuous_pair (operator V X * operator V Y)
  have h₁ := continuous_pair (operator V X * P * operator V Y)
  have h₂ := continuous_pair (operator V Y * P * operator V X)
  dsimp only
  simp only [Flow.compress_apply,Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  change ⟪W x,operator V X (operator V Y (W y))⟫_ℂ =
      ⟪W x,operator V X (P (operator V Y (W y)))⟫_ℂ ∧
    ⟪W x,operator V X (operator V Y (W y))⟫_ℂ =
      ⟪W x,operator V Y (P (operator V X (W y)))⟫_ℂ
  refine (time_dense b hv ht hs).induction_on₂
    ((isClosed_eq h₀ h₁).inter (isClosed_eq h₀ h₂)) ?_ x y
  exact heat_identity b hv ht hs hc h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip
