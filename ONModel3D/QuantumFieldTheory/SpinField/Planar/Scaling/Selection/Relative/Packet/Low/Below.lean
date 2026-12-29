module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Low.Core
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Low.Ball
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Verify the sphere comparison for the reports of one potential.
Zero root gradient gives the global balance. The reading of the
sphere is constant inside and exact outside, up to local tails. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Low

open Critical MeasureTheory Filter Stress Reference Meet.Reading Finset
open Equator.Rigid (normalizedLaw normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Letter.Packet.Field Letter.Packet.Field.Plane.Vertex
open Letter.Packet.Field.Low (Observation Outer)
open Letter.Packet.Field.Plane (lift lift_norm partialSum partial_norm partial_local pair price price_nonneg tail)
open LocalTest (regular)
open Meet.Restart.Layer (region gradient shiftMap)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Annulus.Symmetry (mem_eigen)
open scoped Topology RealInnerProductSpace Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ d : ℝ} {m : ℕ} {v : Model Q Δ m A}
    {x : regular v.fixed} {z : space Q Δ} (hj : Joint Q)

def sphere (f : ∀ N : ℕ, (↥(box N) → A) → ℝ) (M : ℕ) : Radial.Ambient Q :=
  chart v.system hj 0 (Model.ball M) ((v.cylinder (f M)).read v.system)

theorem sphere_screen (f : ∀ N : ℕ, (↥(box N) → A) → ℝ) (M : ℕ) :
    screen (v := v) hj f (8*M) = sphere (v := v) hj f M := by
  change sphere (v := v) hj f (8*M/8) = _
  rw [Nat.mul_div_cancel_left _ (by norm_num)]

def report (v : Model Q Δ m A) (x : regular v.fixed)
    (f : ∀ N : ℕ, (↥(box N) → A) → ℝ) (M : ℕ) (i : Site) : ℝ :=
  ⟪sphere (v := v) hj f M,lift v (shiftMap v.fixed v.homogeneous i x).val⟫

variable {f : ∀ N : ℕ, (↥(box N) → A) → ℝ}
    (hf : ∀ N, (partialSum v x N).val = (Hilbert.tests v.q).expand (box N) (f N))

include hf in
theorem sphere_norm (M : ℕ) : ‖sphere (v := v) hj f M‖ ≤ ‖x.val‖ := by
  rw [← sphere_screen]
  exact screen_norm hj hf _

theorem shift_norm (v : Model Q Δ m A) (y : regular v.fixed) (i : Site) :
    ‖(shiftMap v.fixed v.homogeneous i y).val‖ = ‖y.val‖ := Field.Plane.isometry v i y

include hf in
theorem report_out {M n : ℕ} (hn : n ≤ M) {i : Site}
    (hi : 2*((M:ℝ)+1) + 2*((n:ℝ)+1) < QFTInfra.Foundation.radius (embed i)) :
    |pair v x x i - report hj v x f M i| ≤ 3*‖x.val‖*price v x 4 / ((n:ℝ)+1)^4 := by
  let P := price v x 4
  have hP : 0 ≤ P := price_nonneg v x 4
  let y := partialSum v x M
  let u := partialSum v x n
  let S := shiftMap v.fixed v.homogeneous i
  let Z := sphere (v := v) hj f M
  have hu : ‖(x-u).val‖ ≤ P/((n:ℝ)+1)^4 := tail v x n 4
  have hy : ‖(x-y).val‖ ≤ P/((n:ℝ)+1)^4 := (tail v x M 4).trans (by
    refine div_le_div_of_nonneg_left hP (by positivity) (pow_le_pow_left₀ (by positivity) ?_ 4)
    have : (n:ℝ) ≤ M := by exact_mod_cast hn
    linarith only [this])
  have h₁ : ⟪y.val,(S u).val⟫ = ⟪Z,lift v (S u).val⟫ := by
    rw [hf M]
    exact outside_pair hj v hi (f M) (hf n)
  have h₂ : |⟪(x-y).val,(S x).val⟫| ≤ P/((n:ℝ)+1)^4*‖x.val‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul hy (shift_norm v x i).le
      (norm_nonneg _) (by positivity))
  have h₃ : |⟪y.val,(S (x-u)).val⟫| ≤ ‖x.val‖*(P/((n:ℝ)+1)^4) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul (partial_norm v x M)
      ((shift_norm v (x-u) i).trans_le hu) (norm_nonneg _) (norm_nonneg _))
  have h₄ : |⟪Z,lift v (S (x-u)).val⟫| ≤ ‖x.val‖*(P/((n:ℝ)+1)^4) :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul (sphere_norm hj hf M)
      ((lift_norm v _).trans ((shift_norm v (x-u) i).trans_le hu)) (norm_nonneg _) (norm_nonneg _))
  have h₅ : pair v x x i - report hj v x f M i =
      ⟪(x-y).val,(S x).val⟫ + ⟪y.val,(S (x-u)).val⟫ - ⟪Z,lift v (S (x-u)).val⟫ := by
    change ⟪x.val,(S x).val⟫ - ⟪Z,lift v (S x).val⟫ = _
    simp only [map_sub,Submodule.coe_sub,inner_sub_left,inner_sub_right]
    linarith only [h₁]
  rw [h₅]
  refine (abs_sub _ _).trans (((add_le_add (abs_add_le _ _) le_rfl).trans
    (add_le_add (add_le_add h₂ h₃) h₄)).trans_eq ?_)
  ring

theorem Leading.report_in (h : Leading v x d z) (h₀ : 1 ≤ d) (hd : d < 3/2)
    (he : Outer v) (a : Observation v d z)
    (hf : ∀ N, (partialSum v x N).val = (Hilbert.tests v.q).expand (box N) (f N))
    (κ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, ∀ (n : ℕ) (i : Site), M ≤ κ*n →
      2*((n:ℝ)+1) + QFTInfra.Foundation.radius (embed i) ≤ 2*((M:ℝ)+1) →
      report hj v x f M i ≤ (‖z‖^2+ε) * (2*((M:ℝ)+1))^(-(2*d)) := by
  let P := price v x 4
  have hP : 0 ≤ P := price_nonneg v x 4
  let r (N : ℕ) := (Model.ball N).val
  let X (N : ℕ) := (v.cylinder (f N)).read v.system
  have hr (N : ℕ) : 0 < r N := (Model.ball N).property
  have hs := h.sharp (by linarith only [hd]) he hf
  have hb := hs.norm.eventually (gt_mem_nhds (lt_add_one ‖z‖))
  have ha : Tendsto (fun n => a.read (partialSum v x n)) atTop (𝓝 (‖z‖^2)) := by
    have ht := approach a x hf
    rw [h.read h.mode a,real_inner_self_eq_norm_sq] at ht
    exact ht.congr fun n => (a.local_read (hf n)).symm
  have ha' := ha.eventually (gt_mem_nhds (show ‖z‖^2 < ‖z‖^2+ε/3 by linarith only [hε]))
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hb.and ha')
  have hc := (hs.sub_const z).norm
  rw [sub_self,norm_zero] at hc
  have h₁ := (hc.mul_const ((κ:ℝ)^d*(‖z‖+1))).eventually
    (gt_mem_nhds (show 0*((κ:ℝ)^d*(‖z‖+1)) < ε/3 by linarith only [hε]))
  have h₂ : ∀ᶠ M : ℕ in atTop, 16*(κ:ℝ)^4*(‖x.val‖*P)/r M < ε/3 :=
    (tendsto_const_nhds.div_atTop ball_top).eventually
      (gt_mem_nhds (show 0 < ε/3 by linarith only [hε]))
  filter_upwards [h₁,h₂,eventually_ge_atTop (κ*N+1)] with M h₁ h₂ hM n i hn hi
  have hκ : 1 ≤ κ := by
    by_contra hh
    have : κ = 0 := by omega
    subst κ
    omega
  have hNn : N ≤ n := by
    by_contra! hh
    have := Nat.mul_le_mul_left κ hh.le
    omega
  obtain ⟨h₃,h₄⟩ := hN n hNn
  have hκ₀ : (0:ℝ) < κ := Nat.cast_pos.mpr (by omega)
  have hR : r M ≤ κ*r n := by
    change 2*((M:ℝ)+1) ≤ κ*(2*((n:ℝ)+1))
    have hh : M+1 ≤ κ*(n+1) := by rw [mul_add]; omega
    have hh' : (M:ℝ)+1 ≤ κ*((n:ℝ)+1) := by exact_mod_cast hh
    linarith only [hh']
  have hR₁ : 1 ≤ r M := ball_one M
  let S := shiftMap v.fixed v.homogeneous i
  let u := partialSum v x n
  let Z := sphere (v := v) hj f M
  let T := (r M)^(-(2*d))
  have hT : 0 < T := Real.rpow_pos_of_pos (hr M) _
  let p := (r M)^d
  have hp : 0 < p := Real.rpow_pos_of_pos (hr M) _
  have hpT : p⁻¹*p⁻¹ = T := by
    unfold p T
    rw [← Real.rpow_neg (hr M).le,← Real.rpow_add (hr M)]
    congr 1
    ring
  have e₁ : ⟪Z,lift v (S (x-u)).val⟫ ≤ ε/3*T := by
    have hu : ‖(x-u).val‖ ≤ P/((n:ℝ)+1)^4 := tail v x n 4
    refine (real_inner_le_norm _ _).trans ((mul_le_mul (sphere_norm hj hf M)
      ((lift_norm v _).trans ((shift_norm v (x-u) i).trans_le hu))
      (norm_nonneg _) (norm_nonneg _)).trans ?_)
    have h₅ : 1/((n:ℝ)+1)^4 ≤ 16*(κ:ℝ)^4/(r M)^4 := by
      rw [div_le_div_iff₀ (by positivity) (pow_pos (hr M) 4),one_mul]
      refine (pow_le_pow_left₀ (hr M).le hR 4).trans_eq ?_
      change ((κ:ℝ)*(2*((n:ℝ)+1)))^4 = _
      ring
    have h₆ : 1/(r M)^4 ≤ T/r M := by
      rw [div_le_div_iff₀ (pow_pos (hr M) 4) (hr M),one_mul]
      have h₇ : (r M)^(-(3:ℝ)) ≤ T :=
        Real.rpow_le_rpow_of_exponent_le hR₁ (by linarith only [hd])
      have h₈ : (r M)^(-(3:ℝ))*(r M)^4 = r M := by
        rw [Real.rpow_neg (hr M).le,Real.rpow_ofNat]
        field_simp
      exact h₈.symm.le.trans (mul_le_mul_of_nonneg_right h₇ (pow_nonneg (hr M).le 4))
    calc
      _ = ‖x.val‖*P*(1/((n:ℝ)+1)^4) := by ring
      _ ≤ ‖x.val‖*P*(16*(κ:ℝ)^4/(r M)^4) := mul_le_mul_of_nonneg_left h₅ (by positivity)
      _ = 16*(κ:ℝ)^4*(‖x.val‖*P)*(1/(r M)^4) := by ring
      _ ≤ 16*(κ:ℝ)^4*(‖x.val‖*P)*(T/r M) := mul_le_mul_of_nonneg_left h₆ (by positivity)
      _ = 16*(κ:ℝ)^4*(‖x.val‖*P)/r M*T := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h₂.le hT.le
  have e₂ := inside_pair hj a (mem_eigen.mp h.mode.1) h.lowest hi (X M)
    (partial_local v x n) (hf n)
  have e₃ : ‖X M - p⁻¹ • z‖ * ‖X n‖ ≤ ε/3*T := by
    have h₅ : ‖X M - p⁻¹ • z‖ = p⁻¹*‖p • X M - z‖ := by
      rw [← Real.norm_of_nonneg (inv_pos.mpr hp).le,← norm_smul,smul_sub,inv_smul_smul₀ hp.ne',
        Real.norm_of_nonneg (inv_pos.mpr hp).le]
    have h₆ : ‖X n‖ ≤ (κ:ℝ)^d*(‖z‖+1)*p⁻¹ := by
      have hq := Real.rpow_pos_of_pos (hr n) d
      rw [norm_smul,Real.norm_of_nonneg hq.le] at h₃
      have h₇ := Real.rpow_le_rpow (hr M).le hR (zero_le_one.trans h₀)
      rw [Real.mul_rpow hκ₀.le (hr n).le] at h₇
      rw [← div_eq_mul_inv,le_div_iff₀ hp]
      calc
        _ ≤ ‖X n‖*((κ:ℝ)^d*(r n)^d) := mul_le_mul_of_nonneg_left h₇ (norm_nonneg _)
        _ = (κ:ℝ)^d*((r n)^d*‖X n‖) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h₃.le (Real.rpow_nonneg hκ₀.le d)
    rw [h₅]
    refine (mul_le_mul_of_nonneg_left h₆ (by positivity)).trans ?_
    calc
      _ = ‖p • X M - z‖*((κ:ℝ)^d*(‖z‖+1))*(p⁻¹*p⁻¹) := by ring
      _ ≤ _ := by
        rw [hpT]
        exact mul_le_mul_of_nonneg_right h₁.le hT.le
  have e₄ : ⟪Z,lift v (S u).val⟫ ≤ (‖z‖^2+ε/3)*T + ε/3*T := by
    have h₅ := (abs_le.mp (e₂.trans e₃)).2
    have h₆ := mul_le_mul_of_nonneg_right h₄.le hT.le
    have h₇ : p⁻¹*(p⁻¹*a.read u) = a.read u*T := by rw [← hpT]; ring
    change ⟪Z,lift v (S u).val⟫ - p⁻¹*(p⁻¹*a.read u) ≤ _ at h₅
    rw [h₇] at h₅
    linarith only [h₅,h₆]
  have e₅ : report hj v x f M i = ⟪Z,lift v (S (x-u)).val⟫ + ⟪Z,lift v (S u).val⟫ := by
    rw [← inner_add_right,← map_add,← Submodule.coe_add,← map_add,sub_add_cancel]
    rfl
  change _ ≤ (‖z‖^2+ε)*T
  rw [e₅]
  linarith only [e₁,e₄]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Low
end
