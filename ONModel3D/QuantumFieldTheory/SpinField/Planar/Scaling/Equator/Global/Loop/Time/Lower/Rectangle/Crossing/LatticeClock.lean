module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Clock
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Ring

/-! An integral-rate transfer clock with exponentially small regularization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Crossing

open Filter Complex MeasureTheory
open Light (Index)
open Light.Plane (speed speed_pos speed_limit step step_norm step_positive transfer transfer_norm
  transfer_positive layerPower count clock clock_power)
open Light.Ultra
open Equator.Plane.Bridge (Config)
open NonGaussian (betaChi)
open scoped Topology

def R (t : ℕ → ℝ) (p : Index) : ℝ := (⌊speed t p⌋₊ : ℝ) + 1

theorem R_nat (t : ℕ → ℝ) (p : Index) : R t p = ((⌊speed t p⌋₊ + 1 : ℕ) : ℝ) := by
  simp only [R,Nat.cast_add,Nat.cast_one]

theorem speed_lt_R (t : ℕ → ℝ) (p : Index) : speed t p < R t p :=
  Nat.lt_floor_add_one _

theorem R_pos (t : ℕ → ℝ) (p : Index) : 0 < R t p :=
  (speed_pos t p).trans (speed_lt_R t p)

variable {ν : ProbabilityMeasure Config}

theorem transfer_contract (hν : IsFreeBoundaryState betaChi ν) (p : Index) :
    ‖transfer (step hν) p‖ ≤ 1 :=
  (transfer_norm _ p).trans (step_norm hν)

def latticeClock (hν : IsFreeBoundaryState betaChi ν) (t : ℕ → ℝ) : Flow Light.Wave.Layer :=
  Light.Energy.flow fun p =>
    (Light.Energy.step (transfer (step hν) p) (transfer_positive _ p (step_positive hν))
      (transfer_contract hν p) (R_pos t p) (Real.exp_pos (-R t p))).choose

theorem latticeClock_step (hν : IsFreeBoundaryState betaChi ν) (t : ℕ → ℝ) (p : Index) :
    (latticeClock hν t).T p ((((R t p)⁻¹ : ℝ) : ℂ) * I) =
      (((1 + Real.exp (-R t p))⁻¹ : ℝ) : ℂ) •
        (transfer (step hν) p + (Real.exp (-R t p) : ℂ) • 1) :=
  (Light.Energy.step (transfer (step hν) p) (transfer_positive _ p (step_positive hν))
    (transfer_contract hν p) (R_pos t p) (Real.exp_pos (-R t p))).choose_spec.1

private theorem flow_power_error {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℂ (E i)] [∀ i, CompleteSpace (E i)]
    (D : Flow E) (p : ι) (m : ℕ) {r e : ℝ} (hr : 0 < r) (he : 0 < e)
    (A : E p →L[ℂ] E p) (hA : ‖A‖ ≤ 1)
    (hstep : D.T p (((r⁻¹ : ℝ) : ℂ)*I) = (((1+e)⁻¹ : ℝ) : ℂ) • (A + (e : ℂ) • 1)) :
    ‖D.T p ((((m : ℝ)*r⁻¹ : ℝ) : ℂ)*I) - A^m‖ ≤ (m : ℝ)*(e*2) := by
  rw [D.power_heat p r m]
  have hi : 0 ≤ (((r⁻¹ : ℝ) : ℂ)*I).im := by simpa using (inv_pos.mpr hr).le
  refine Light.Energy.pow_error (D.bound p _ hi) hA ?_ m
  rw [hstep]
  exact Light.Energy.regularize_error hA he

theorem latticeClock_power (hν : IsFreeBoundaryState betaChi ν) (t : ℕ → ℝ) (p : Index) (m : ℕ) :
    ‖(latticeClock hν t).T p ((((m : ℝ) * (R t p)⁻¹ : ℝ) : ℂ) * I) -
      (transfer (step hν) p)^m‖ ≤ (m : ℝ) * (Real.exp (-R t p) * 2) :=
  flow_power_error (latticeClock hν t) p m (R_pos t p) (Real.exp_pos (-R t p))
    (transfer (step hν) p) (transfer_contract hν p) (latticeClock_step hν t p)

variable {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter Index}

theorem R_atTop (hV : (V : Filter Index) ≤ Light.mesh U) (ht : Tendsto t U atTop) :
    Tendsto (R t) V atTop :=
  tendsto_atTop_mono (fun p => (speed_lt_R t p).le) (speed_limit hV ht)

private theorem speed_ratio (hV : (V : Filter Index) ≤ Light.mesh U) (ht : Tendsto t U atTop) :
    Tendsto (fun p => speed t p * (R t p)⁻¹) V (𝓝 1) := by
  have hsmall : Tendsto (fun p => (R t p-speed t p)*(R t p)⁻¹) V (𝓝 0) := by
    refine squeeze_zero (fun p => mul_nonneg (sub_nonneg.mpr (speed_lt_R t p).le)
      (inv_nonneg.mpr (R_pos t p).le)) ?_ (tendsto_inv_atTop_zero.comp (R_atTop hV ht))
    intro p
    have hp : R t p-speed t p ≤ 1 := by
      exact sub_le_iff_le_add.mpr
        ((add_le_add (Nat.floor_le (speed_pos t p).le) (le_refl (1:ℝ))).trans_eq (add_comm _ _))
    simpa only [one_mul,Function.comp_apply] using mul_le_mul_of_nonneg_right hp (inv_nonneg.mpr (R_pos t p).le)
  have hlim : Tendsto (fun p => 1 - (R t p-speed t p)*(R t p)⁻¹) V (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hsmall
  refine hlim.congr fun p => ?_
  rw [sub_mul,mul_inv_cancel₀ (R_pos t p).ne',sub_sub_cancel]

theorem latticeClock_heat (hν : IsFreeBoundaryState betaChi ν)
    (hV : (V : Filter Index) ≤ Light.mesh U) (ht : Tendsto t U atTop) {s : ℝ} (hs : 0 < s) :
    (latticeClock hν t).evolution V ((s : ℂ) * I) = (clock hν t).evolution V ((s : ℂ) * I) := by
  have hraw : Tendsto (fun p => (count t s p.1 : ℝ)*(speed t p)⁻¹) V (𝓝 s) :=
    (Light.Energy.tick_limit hs).comp (speed_limit hV ht)
  have hm : Tendsto (fun p => (count t s p.1 : ℝ)*(R t p)⁻¹) V (𝓝 s) := by
    have hlim := hraw.mul (speed_ratio hV ht)
    rw [mul_one] at hlim
    refine hlim.congr fun p => ?_
    rw [mul_assoc,inv_mul_cancel_left₀ (speed_pos t p).ne']
  have hp : Tendsto (fun p => (count t s p.1 : ℝ)*(Real.exp (-R t p)*2)) V (𝓝 0) := by
    have hbase : Tendsto (fun r : ℝ => (2*s)*(r*Real.exp (-r))) atTop (𝓝 0) := by
      simpa only [Real.rpow_one,neg_one_mul,mul_zero] using
        (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 1 one_pos).const_mul (2*s)
    refine squeeze_zero (fun _ => mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (Real.exp_pos _).le zero_le_two)) ?_ (hbase.comp (R_atTop hV ht))
    intro p
    have hcount : (count t s p.1 : ℝ) ≤ R t p*s :=
      (Nat.floor_le (mul_nonneg (speed_pos t p).le hs.le)).trans
        (mul_le_mul_of_nonneg_right (speed_lt_R t p).le hs.le)
    calc
      _ ≤ (R t p*s)*(Real.exp (-R t p)*2) :=
        mul_le_mul_of_nonneg_right hcount (mul_nonneg (Real.exp_pos _).le zero_le_two)
      _ = _ := by dsimp only [Function.comp_apply]; ring
  rw [clock_power hν hV ht hs]
  exact (latticeClock hν t).evolution_power V (R_pos t) (fun p => Real.exp_pos (-R t p))
    (transfer (step hν)) (transfer_contract hν) (latticeClock_step hν t) hs hm hp (fun _ => rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Crossing
end
