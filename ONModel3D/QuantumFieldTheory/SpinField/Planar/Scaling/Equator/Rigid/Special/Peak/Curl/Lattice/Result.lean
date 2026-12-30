module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Curl.Lattice.Approximation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Curl.Linear.Result
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The free-wall curl bound holds at each real scale on the physical mesh.
The factor from rounding is bounded uniformly by four. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Lattice

open Critical NonGaussian MeasureTheory QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction Mesh Response
open Selection.Observation.Estimate.Discrete.Common
open Selection.Observation.Estimate.Discrete.Change
open Equator.Trace.Source.Local.Report
open Equator.Trace.Source.Local.Report.External
open Selection.Network.Eliminate.Origin.Cap.Law (scales reach_fits)
open Filter
open Mesh.Root (Nets)
open Real (exp)
open Selection.Observation.Estimate.Discrete (Raw vector)
open Linear (Entries)
open Grid (entryPrice entryPrice_pos)

variable {ν : Grid.Law} {α κ A D β P K c₀ C₀ ρ : ℝ} {k : ℕ}

theorem curled (hν : IsFreeBoundaryState betaChi ν) (W : Grid.Window) (hk : 4 ≤ (k:ℝ))
    (hc : ∃ b : ℝ, ∀ R ≥ b, ∀ N ≥ b, Rotation.Control ν R N)
    (hr : Nets.Planes ν α) (hp : Parameters α κ) (hA : 1 < A) (hsize : κ*A*3 < 1)
    (hβ : 0 < β) (hP : 0 < P) (hu : Rigid.More.Uniform 0 ν W k D β P)
    (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hρ : 1 < A*ρ) (hv : ReverseMoment ν ρ c₀ C₀) :
    ∃ ε > (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ n : ℕ in atTop,
      let h := reportScale α κ n
      let Y := reading (Grid.Net.reading W ν (Grid.heights k D) k) (reportScale α κ) A n
      ∀ (s : ℝ) (a : Spacing), ⌊s⌋₊ = n → a.val⁻¹ = s → Curled s (vector a Y) (C * h^ε) := by
  obtain ⟨ε,hε,C,hC,h⟩ := Linear.stokes hν W hk hc hr hp hA hsize hβ hP hu hc₀ hC₀ hρ hv one_pos
  obtain ⟨_,_,hY⟩ := Linear.entries hν W (Grid.heights k D) hk hp (zero_lt_one.trans hA).le
  obtain ⟨J,hJ,hprice⟩ := Linear.read_price
  let L := entryPrice W k 2
  have hL : 0 < L := entryPrice_pos W hk 2
  refine ⟨min ε 1,lt_min hε one_pos,4*(C + 6*J*L),by positivity,?_⟩
  filter_upwards [h,hY,hprice,eventually_ge_atTop 2]
    with n ht hy hpr hn u Y s a hs ha f hf i j
  obtain ⟨hs',_,_,hx⟩ := scale_floor hn hs
  have hn' : 0 < n := by omega
  have hu' : 0 < u := reportScale_pos ..
  have hle : u ≤ 1 := reportScale_le_one ..
  have hw : 16*n ≤ ⌊16*s⌋₊ := by
    apply Nat.le_floor
    rw [Nat.cast_mul,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left (by rw [← hs]; exact Nat.floor_le hs'.le) (by norm_num)
  have he : Entries n Y (L * n * u) := hy.2.1
  obtain ⟨g,ho,hb,hg⟩ := approximate hf hn hs
  let T := column (second n (samples s f)) i j
  let S := column (derivative n g) i j
  have h₁ : prediction (Linear.read n Y S) ⌊16*s⌋₊ ≤ C * u^ε := by
    unfold S
    rw [read_derivative hy.2.2]
    exact ht hw (supported ho i j) (controlled hb i j)
  have h₂ : prediction (Linear.read n Y (T-S)) ⌊16*s⌋₊ ≤ 6*J*L*u := by
    refine (hpr hw (by positivity) he (by positivity : 0 ≤ 6*(n:ℝ)⁻¹)
      (fun z _ => column_error hg i j z)).trans_eq ?_
    field_simp
  have h₃ := prediction_add_le (he.read_bounded S) (he.read_bounded (T-S)) ⌊16*s⌋₊
  rw [Linear.read_sub_left,add_sub_cancel,← Linear.read_sub_left] at h₃
  rw [smear_curl hs' (by omega) hf Y a ha,hs,prediction_smul,abs_of_nonneg (sq_nonneg _),
    mul_assoc 4,add_mul]
  refine mul_le_mul ((pow_le_pow_left₀ (by positivity) hx 2).trans_eq (by norm_num))
    (h₃.trans ((add_le_add h₁ h₂).trans (add_le_add ?_ ?_))) (prediction_nonneg ..)
    (by norm_num)
  · exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hu' hle (min_le_left _ _)) hC.le
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  simpa only [Real.rpow_one] using
    Real.rpow_le_rpow_of_exponent_ge hu' hle (min_le_right ε 1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.WallFilter.Lattice
