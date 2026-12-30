module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Cone.Physical.Clock
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Frequency.Identify

/-! The strip test gives both orders of the time-zero product.
First compare regularized states and then use the dense range of
strictly positive heat on the physical sector. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Length (Band)
open scoped Topology InnerProductSpace

open Ultra Recover Complex
open Light.Plane (Framed speed speed_pos speed_limit)
open Surface.Strip (Tested)

variable {U : Ultrafilter ℕ} {V : Ultrafilter Index} {t : ℕ → ℝ}
    (β : ℕ → Band) (hv : (V : Filter Index) ≤ mesh U) (ht : Tendsto t U atTop)
    {P : Light.Patch} {X Y : operators Wave.Layer} {s : ℝ}

set_option maxHeartbeats 950000 in
private theorem heat_identity (hs : 0 < s)
    (hc : ∀ᶠ p in V, Commute (X.val p) (Y.val p))
    (h : Tested β hv ht s X Y) (x y : Hilbert β hv ht) :
    let a := time β hv ht ((s:ℂ)*I) x
    let b := time β hv ht ((s:ℂ)*I) y
    let W := realize β hv ht
    let P := ((clock β t).regular V).starProjection
    ⟪W a,operator V X (operator V Y (W b))⟫_ℂ =
      ⟪W a,operator V X (P (operator V Y (W b)))⟫_ℂ ∧
    ⟪W a,operator V X (operator V Y (W b))⟫_ℂ =
      ⟪W a,operator V Y (P (operator V X (W b)))⟫_ℂ := by
  obtain ⟨u,v,hu,hv',hxy⟩ := h x y
  have hz : 0 ≤ ((s:ℂ)*I).im := by simpa using hs.le
  have hpair := Frequency.heat_pair (E := Wave.Layer) (V := V)
    (fun p => transfer (β p.1) p) (fun p => transfer_positive _ p)
    (fun p => transfer_norm _ p)
    (speed_pos t) (speed_limit hv ht) (digits_atTop hv) hs X Y u v hc hxy
  dsimp only at hpair ⊢
  simp only [hu,hv'] at hpair
  simp only [realize_time β hv ht hz]
  unfold clock
  exact hpair

theorem tested_pair (hs : 0 < s) (hc : ∀ᶠ p in V, Commute (X.val p) (Y.val p))
    (h : Tested β hv ht s X Y) (x y : Hilbert β hv ht) :
    let W := realize β hv ht
    let J := inject β hv ht
    let B := (clock β t).compress V
    ⟪W x,operator V X (operator V Y (W y))⟫_ℂ =
      ⟪J x,B X (B Y (J y))⟫_ℂ ∧
    ⟪W x,operator V X (operator V Y (W y))⟫_ℂ =
      ⟪J x,B Y (B X (J y))⟫_ℂ := by
  let W := realize β hv ht
  let P := ((clock β t).regular V).starProjection
  have continuous_pair (A : Ultra.Space V Wave.Layer →L[ℂ] Ultra.Space V Wave.Layer) :
      Continuous (fun p : Hilbert β hv ht × Hilbert β hv ht => ⟪W p.1,A (W p.2)⟫_ℂ) := by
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
  refine (time_dense β hv ht hs).induction_on₂
    ((isClosed_eq h₀ h₁).inter (isClosed_eq h₀ h₂)) ?_ x y
  exact heat_identity β hv ht hs hc h

theorem inject_star_observe (hP : Framed V t P) (hX : Wave.On V P X) (x : Hilbert β hv ht) :
    star ((clock β t).compress V X) (inject β hv ht x) =
      inject β hv ht (star (observe β hv ht X) x) := by
  rw [star_observe,← (clock β t).compress_adjoint V X (dagger X) (.of_forall fun _ => rfl)]
  exact inject_observe β hv ht hP (on_adjoint hX) x

private theorem compress_left (hP : Framed V t P) (hX : Wave.On V P X)
    (Y : operators Wave.Layer) (x y : Hilbert β hv ht) :
    ⟪inject β hv ht x,(clock β t).compress V X
      ((clock β t).compress V Y (inject β hv ht y))⟫_ℂ =
      ⟪x,observe β hv ht X (observe β hv ht Y y)⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_left ((clock β t).compress V X),
    ← ContinuousLinearMap.star_eq_adjoint,inject_star_observe β hv ht hP hX,
    ← pullback_inner,ContinuousLinearMap.star_eq_adjoint,ContinuousLinearMap.adjoint_inner_left]
  rfl

private theorem compress_right (hP : Framed V t P) (hX : Wave.On V P X)
    (Y : operators Wave.Layer) (x y : Hilbert β hv ht) :
    ⟪inject β hv ht x,(clock β t).compress V Y
      ((clock β t).compress V X (inject β hv ht y))⟫_ℂ =
      ⟪x,observe β hv ht Y (observe β hv ht X y)⟫_ℂ := by
  rw [inject_observe β hv ht hP hX,← pullback_inner]
  rfl

theorem tested_product (hs : 0 < s) (hc : ∀ᶠ p in V, Commute (X.val p) (Y.val p))
    (h : Tested β hv ht s X Y) (hP : Framed V t P) (hX : Wave.On V P X)
    (x y : Hilbert β hv ht) :
    ⟪realize β hv ht x,operator V X (operator V Y (realize β hv ht y))⟫_ℂ =
        ⟪x,observe β hv ht X (observe β hv ht Y y)⟫_ℂ ∧
    ⟪realize β hv ht x,operator V X (operator V Y (realize β hv ht y))⟫_ℂ =
        ⟪x,observe β hv ht Y (observe β hv ht X y)⟫_ℂ := by
  obtain ⟨hl,hr⟩ := tested_pair β hv ht hs hc h x y
  exact ⟨hl.trans (compress_left β hv ht hP hX Y x y),
    hr.trans (compress_right β hv ht hP hX Y x y)⟩

theorem tested_commute (hs : 0 < s) (hc : ∀ᶠ p in V, Commute (X.val p) (Y.val p))
    (h : Tested β hv ht s X Y) (hP : Framed V t P) (hX : Wave.On V P X) :
    Commute (observe β hv ht X) (observe β hv ht Y) := by
  refine ContinuousLinearMap.ext fun y => ext_inner_left ℂ fun x => ?_
  obtain ⟨hl,hr⟩ := tested_product β hv ht hs hc h hP hX x y
  exact hl.symm.trans hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane
end
