module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Crossing.LatticeClock
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Crossing.SampleError
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Ring

/-! Integer transfer samples approximate the ordered heat coefficients
uniformly across each full sampled strip. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Crossing

open Filter MeasureTheory
open Light (Index)
open Light.Plane (speed transfer step)
open Light.Ultra
open Light.Frequency (displacedSample)
open Equator.Plane.Bridge (Config)
open NonGaussian (betaChi)
open scoped Topology

variable {ν : ProbabilityMeasure Config} {t : ℕ → ℝ}
    {U : Ultrafilter ℕ} {V : Ultrafilter Index}

def latticeSample (hν : IsFreeBoundaryState betaChi ν) (t : ℕ → ℝ)
    (X Y : operators Light.Wave.Layer) (x y : sections Light.Wave.Layer) (s : ℕ) (p : Index) (j : ℤ) : ℂ :=
  displacedSample (transfer (step hν) p) (X.val p) (Y.val p) (x.val p) (y.val p)
    (s*(⌊speed t p⌋₊+1)) j

theorem raw_samples (hν : IsFreeBoundaryState betaChi ν) (hV : (V : Filter Index) ≤ Light.mesh U)
    (ht : Tendsto t U atTop) (X Y : operators Light.Wave.Layer) (x y : sections Light.Wave.Layer) (s : ℕ) :
    ∀ᶠ p in V, ∀ j : ℕ, 0 < j → (j : ℝ) ≤ (s : ℝ)*R t p →
      let z : ℂ := ((j : ℝ)*(R t p)⁻¹ : ℝ)
      ‖rawPlus (latticeClock hν t) X Y x y s p z - latticeSample hν t X Y x y s p (j : ℤ)‖
          ≤ Real.exp (-(1/2)*R t p) ∧
      ‖rawMinus (latticeClock hν t) X Y x y s p z - latticeSample hν t X Y x y s p (-(j : ℤ))‖
          ≤ Real.exp (-(1/2)*R t p) := by
  obtain ⟨bX,hX⟩ := X.property
  obtain ⟨bY,hY⟩ := Y.property
  obtain ⟨bx,hx⟩ := x.property
  obtain ⟨by',hy⟩ := y.property
  let C := |bx| * |bX| * |bY| * |by'|
  have hbase : Tendsto (fun r : ℝ => (6*(s : ℝ)*C)*(r*Real.exp (-(1/2)*r))) atTop (𝓝 0) := by
    simpa only [Real.rpow_one,mul_zero] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (1/2) (half_pos one_pos)).const_mul (6*(s : ℝ)*C)
  filter_upwards [(hbase.comp (R_atTop hV ht)).eventually_le_const zero_lt_one] with p hp j hj hjr
  let L : ℕ := s*(⌊speed t p⌋₊+1)
  have hL : (L : ℝ) = (s : ℝ)*R t p := by
    rw [R_nat]
    exact Nat.cast_mul ..
  have hjL : j ≤ L := by
    rw [← hL] at hjr
    exact Nat.cast_le.mp hjr
  have hcoef : ‖x.val p‖*‖X.val p‖*‖Y.val p‖*‖y.val p‖ ≤ C := by
    dsimp only [C]
    gcongr
    · exact (hx p).trans (le_abs_self _)
    · exact (hX p).trans (le_abs_self _)
    · exact (hY p).trans (le_abs_self _)
    · exact (hy p).trans (le_abs_self _)
  have hcost : 3*(L : ℝ)*(Real.exp (-R t p)*2)*C ≤ Real.exp (-(1/2)*R t p) := by
    have hexp : Real.exp (-R t p) =
        Real.exp (-(1/2)*R t p)*Real.exp (-(1/2)*R t p) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      _ = ((6*(s : ℝ)*C)*(R t p*Real.exp (-(1/2)*R t p)))*Real.exp (-(1/2)*R t p) := by
        rw [hL,hexp]
        ring
      _ ≤ _ := mul_le_of_le_one_left (Real.exp_pos _).le hp
  have hError := raw_sample_error (latticeClock hν t) X Y x y p (R_pos t p) hL hj hjL
    (mul_nonneg (Real.exp_pos (-R t p)).le zero_le_two) (transfer (step hν) p)
    (transfer_contract hν p) (latticeClock_power hν t p)
  have htotal : 3*(L : ℝ)*(Real.exp (-R t p)*2)*
      (‖x.val p‖*‖X.val p‖*‖Y.val p‖*‖y.val p‖) ≤ Real.exp (-(1/2)*R t p) :=
    (mul_le_mul_of_nonneg_left hcoef (by positivity)).trans hcost
  exact ⟨hError.1.trans htotal,hError.2.trans htotal⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Crossing
end
