module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Heat
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Frequency.Identify

/-! # Two time-zero product identities on the physical sector -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Plane

open Filter MeasureTheory
open scoped Topology InnerProductSpace
open StatisticalMechanics UniqueCFT.Entropy
open Equator.Plane (Bit data block layer sample block_mono)
open Equator.Plane.Bridge (Row Config)
open NonGaussian (betaChi)

variable {ν : ProbabilityMeasure Config}
open Ultra Recover

variable {U : Ultrafilter ℕ} {V : Ultrafilter Index} {t : ℕ → ℝ}
    (hν : IsFreeBoundaryState betaChi ν)
    (hv : (V : Filter Index) ≤ mesh U) (ht : Tendsto t U atTop)

open Complex

variable {X Y : operators Wave.Layer} {s : ℝ}

/-- Test a single ordered pair of readings against physical inputs.
The two lattice vectors may be chosen after fixing the physical states. -/
def Tested (s : ℝ) (X Y : operators Wave.Layer) : Prop :=
  ∀ x y : Hilbert hν hv ht, ∃ u v : sections Wave.Layer,
    vector V u = realize hν hv ht x ∧ vector V v = realize hν hv ht y ∧
    ∀ odd, Frequency.Vanishes (transfer (step hν)) V (speed t) s X Y u v odd

private theorem heat_identity (hs : 0 < s)
    (hc : ∀ᶠ p in V, Commute (X.val p) (Y.val p))
    (h : Tested hν hv ht s X Y) (x y : Hilbert hν hv ht) :
    let a := time hν hv ht ((s:ℂ)*I) x
    let b := time hν hv ht ((s:ℂ)*I) y
    let W := realize hν hv ht
    let P := ((clock hν t).regular V).starProjection
    ⟪W a,operator V X (operator V Y (W b))⟫_ℂ =
      ⟪W a,operator V X (P (operator V Y (W b)))⟫_ℂ ∧
    ⟪W a,operator V X (operator V Y (W b))⟫_ℂ =
      ⟪W a,operator V Y (P (operator V X (W b)))⟫_ℂ := by
  obtain ⟨u,v,hu,hv',hxy⟩ := h x y
  have hz : 0 ≤ ((s:ℂ)*I).im := by simpa using hs.le
  dsimp only
  rw [← realize_time hν hv ht hz,← realize_time hν hv ht hz,← hu,← hv']
  exact Frequency.heat_pair (transfer (step hν))
    (fun p => transfer_positive _ p (step_positive hν))
    (fun p => (transfer_norm _ p).trans (step_norm hν))
    (speed_pos t) (speed_limit hv ht) (digits_atTop hv) hs X Y u v hc hxy

theorem tested_pair (hs : 0 < s) (hc : ∀ᶠ p in V, Commute (X.val p) (Y.val p))
    (h : Tested hν hv ht s X Y) (x y : Hilbert hν hv ht) :
    let W := realize hν hv ht
    let J := inject hν hv ht
    let B := (clock hν t).compress V
    ⟪W x,operator V X (operator V Y (W y))⟫_ℂ =
      ⟪J x,B X (B Y (J y))⟫_ℂ ∧
    ⟪W x,operator V X (operator V Y (W y))⟫_ℂ =
      ⟪J x,B Y (B X (J y))⟫_ℂ := by
  let W := realize hν hv ht
  let P := ((clock hν t).regular V).starProjection
  have continuous_pair (A : Ultra.Space V Wave.Layer →L[ℂ] Ultra.Space V Wave.Layer) :
      Continuous (fun p : Hilbert hν hv ht × Hilbert hν hv ht => ⟪W p.1,A (W p.2)⟫_ℂ) := by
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
  refine (time_dense hν hv ht hs).induction_on₂
    ((isClosed_eq h₀ h₁).inter (isClosed_eq h₀ h₂)) ?_ x y
  exact heat_identity hν hv ht hs hc h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Plane
end
