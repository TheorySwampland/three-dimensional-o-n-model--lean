module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Strong.Central
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Choose the magnetic scale at least twenty powers beyond the normalized field direction. This leaves one extra inverse power after integration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong

open Filter MeasureTheory Real Set Critical NonGaussian
open Equator.Quiet.Profile.Insertion (Frame Rate Pricing PositiveSource Edge)
open Equator.Quiet.Profile.Price (Paid)
open QFTInfra.Foundation (Point)
open Stress.Fixed (Observable)
open Cloud (Route time leg)
open scoped Topology
open Cloud (compactPair)
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (cut_zero cut_one cut_mem)
open Equator.Quiet.Profile.Primitive (Control)
open QFTInfra.Foundation (radius)
open Stress.Geometry (radius_pos)
open Motion (LengthPair)
open Expansion (affine)
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {u : Ultrafilter ℕ}
    {F : ℕ → Frame} {a r x l : ℕ → ℝ} {φ : ℝ → ℝ} {H C : ℝ}

    {f g ω : Point 2 → ℝ} {y : Point 2} {M s d b σ R K J : ℝ}
    {N m : ℕ} {z : ℕ → Site}
variable {D V U v t B L ε : ℝ} {j : Site} {n : ℕ} {c : Control} {S : Frame.Shell ν ceiling c}
variable {k p q : ℕ} {η T : ℝ} {P : LengthPair}

theorem powers (hR : 2 ≤ R) (hL : R^N ≤ L) (hk : k+20 ≤ N) (ht : |t| ≤ R^k/L^2) :
    R^k ≤ L ∧ 12*R^2 ≤ L ∧
    R^2/L^2 ≤ (R^(N+8))⁻¹ ∧ |t| ≤ R⁻¹ ∧ |t| *R ≤ (R^(N+8))⁻¹ := by
  have hr : 1 ≤ R := by linarith only [hR]
  have hl := (one_le_pow₀ hr).trans hL
  have hu {j : ℕ} (h : j+(N+8) ≤ N*2) :
      R^j/L^2 ≤ (R^(N+8))⁻¹ := by
    rw [← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul,← pow_add]
    exact (pow_le_pow_right₀ hr h).trans (by rw [pow_mul]; gcongr)
  have hv : |t| *R ≤ (R^(N+8))⁻¹ := by
    refine (mul_le_mul_of_nonneg_right ht (zero_le_one.trans hr)).trans ?_
    rw [div_mul_eq_mul_div,← pow_succ]
    exact hu (by omega)
  refine ⟨(pow_le_pow_right₀ hr (by omega : k ≤ N)).trans hL,?_,hu (by omega),?_,hv⟩
  · have he := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hR 4
    refine le_trans ?_ ((pow_le_pow_right₀ hr (by omega : 4+2 ≤ N)).trans hL)
    rw [pow_add]
    exact mul_le_mul_of_nonneg_right (by linarith only [he]) (sq_nonneg R)
  rw [← one_div,le_div_iff₀ (by positivity)]
  exact hv.trans (inv_le_one_of_one_le₀ (one_le_pow₀ hr))

theorem truncate_price (hR : 1 ≤ R) (J : ℝ) (p q : ℕ) :
    J / R^(p+q*8) / ((R^q)⁻¹)^8 = J * (R^p)⁻¹ := by
  rw [pow_add,pow_mul]
  field_simp

theorem compare_price {X Y Z W : ℝ} (hR : 2 ≤ R) (hL : R^N ≤ L)
    (hk : k+20 ≤ N) (ht : |t| ≤ R^k/L^2) (hB : 1 ≤ B) (hs : 1 ≤ s)
    (hJ : 0 < J) (hK : 1 ≤ K)
    (h₁ : |X-Y| ≤ R^2/L^2 * (2*B*s))
    (h₂ : |Y-Z| ≤ J*(R^(N+8))⁻¹)
    (h₃ : |Z-W| ≤ K*((R^(N+8))⁻¹ + 2*B*s*|t| * R)) :
    |X-W| ≤ (2*B+J+K*(1+2*B))*(R^(N+8))⁻¹*s := by
  obtain ⟨_,_,hu,_,hv⟩ := powers hR hL hk ht
  have hi : (R^(N+8))⁻¹ ≤ (R^(N+8))⁻¹*s := le_mul_of_one_le_right (by positivity) hs
  refine (abs_sub_le _ Y _).trans ((add_le_add h₁
    ((abs_sub_le _ Z _).trans (add_le_add h₂ h₃))).trans ?_)
  linarith only [mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ 2*B*s),
    mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ K*2*B*s),
    mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ J+K)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong
end
