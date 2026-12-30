module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Word
public import UniqueCFT.Analysis.Modular.Algebra
import UniqueCFT.Analysis.Modular.BoundedOrbit
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A vector is near the orbit of a ball of an algebra as soon as every
vector reads it nearly as well as this ball does. A power of the reading
of the unit ball is enough, at the price of a large ball. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Filter Set
open UniqueCFT.Modular
open scoped Topology InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : VonNeumannAlgebra H} {Ω x : H}

theorem exists_near (hc : Cyclic N.commutant Ω) {B δ : ℝ} (hB : 0 ≤ B)
    (h : ∀ v, ‖v‖ ≤ 1 → ‖⟪v,x⟫_ℂ‖ ≤ δ + B * sight N Ω v) :
    ∃ Y ∈ N, ‖Y‖ ≤ B ∧ ‖x - Y Ω‖ ≤ δ := by
  let : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal ℂ H
  let K : Set H := {y | ∃ Y ∈ N, ‖Y‖ ≤ B ∧ Y Ω = y}
  have hne : K.Nonempty := ⟨0,0,zero_mem N,by simpa using hB,by simp⟩
  have hcl : IsClosed K := by
    refine isClosed_of_closure_subset fun y hy => ?_
    obtain ⟨u,hu,hl⟩ := mem_closure_iff_seq_limit.mp hy
    choose Y hY hn he using hu
    obtain ⟨T,hT,hT',hy',-⟩ := limit_of_vacuum hc hY hB hn (hl.congr fun n => (he n).symm)
    exact ⟨T,hT,hT',hy'⟩
  have hconv : Convex ℝ K := by
    rintro _ ⟨Y,hY,hn,rfl⟩ _ ⟨Z,hZ,hm,rfl⟩ a b ha hb hab
    refine ⟨(a:ℂ) • Y + (b:ℂ) • Z,add_mem (N.toStarSubalgebra.smul_mem hY _)
      (N.toStarSubalgebra.smul_mem hZ _),(norm_add_le _ _).trans ?_,by simp⟩
    rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ha,
      Real.norm_of_nonneg hb]
    calc a * ‖Y‖ + b * ‖Z‖ ≤ a * B + b * B := by gcongr
      _ = B := by rw [← add_mul, hab, one_mul]
  obtain ⟨p,⟨Y,hY,hn,rfl⟩,hp⟩ := exists_norm_eq_iInf_of_complete_convex hne hcl.isComplete hconv x
  have hmin := (norm_eq_iInf_iff_real_inner_le_zero hconv ⟨Y,hY,hn,rfl⟩).mp hp
  refine ⟨Y,hY,hn,?_⟩
  rcases (norm_nonneg (x - Y Ω)).eq_or_lt with h₀ | h₀
  · rw [← h₀]
    have h₁ := h 0 (by simp)
    have h₂ : sight N Ω (0:H) = 0 := by simp [sight]
    rwa [inner_zero_left, norm_zero, h₂, mul_zero, add_zero] at h₁
  have hre (Z : H →L[ℂ] H) (hZ : Z ∈ N) (hZ' : ‖Z‖ ≤ B) :
      (⟪x - Y Ω,Z Ω⟫_ℂ).re ≤ (⟪x - Y Ω,Y Ω⟫_ℂ).re := by
    have h := hmin (Z Ω) ⟨Z,hZ,hZ',rfl⟩
    change (⟪x - Y Ω,Z Ω - Y Ω⟫_ℂ).re ≤ 0 at h
    rw [inner_sub_right, Complex.sub_re] at h
    linarith only [h]
  have hs : B * sight N Ω (x - Y Ω) ≤ (⟪x - Y Ω,Y Ω⟫_ℂ).re := by
    have : Nonempty {Y : H →L[ℂ] H // Y ∈ N ∧ ‖Y‖ ≤ 1} := ⟨⟨0,zero_mem N,by simp⟩⟩
    rw [sight, Real.mul_iSup_of_nonneg hB]
    refine ciSup_le fun Z => ?_
    let z := ⟪x - Y Ω,Z.val Ω⟫_ℂ
    obtain ⟨c,hc₁,hc₂⟩ : ∃ c : ℂ, ‖c‖ = 1 ∧ c * z = ‖z‖ := by
      rcases eq_or_ne z 0 with hz | hz
      · exact ⟨1,norm_one,by rw [hz, mul_zero, norm_zero, Complex.ofReal_zero]⟩
      · have hz' : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
        refine ⟨star z / ‖z‖,?_,?_⟩
        · rw [norm_div, norm_star, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr hz)]
        · rw [div_mul_eq_mul_div, div_eq_iff hz', Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
            Complex.normSq_eq_norm_sq]
          push_cast
          ring
    have hh := hre (((B:ℂ) * c) • Z.val) (N.toStarSubalgebra.smul_mem Z.property.1 _) (by
      rw [norm_smul, norm_mul, hc₁, Complex.norm_real, Real.norm_of_nonneg hB, mul_one]
      exact mul_le_of_le_one_right hB Z.property.2)
    rw [smul_apply, inner_smul_right, mul_assoc, show c * ⟪x - Y Ω,Z.val Ω⟫_ℂ = ‖z‖ from hc₂,
      ← Complex.ofReal_mul, Complex.ofReal_re] at hh
    exact hh
  have hv := h (((‖x - Y Ω‖⁻¹ : ℝ) : ℂ) • (x - Y Ω)) (by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.mpr h₀).le, inv_mul_cancel₀ h₀.ne'])
  have hsc : sight N Ω (((‖x - Y Ω‖⁻¹ : ℝ) : ℂ) • (x - Y Ω)) = ‖x - Y Ω‖⁻¹ * sight N Ω (x - Y Ω) := by
    rw [sight, sight, Real.mul_iSup_of_nonneg (inv_pos.mpr h₀).le]
    refine iSup_congr fun Z => ?_
    rw [inner_smul_left, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg (inv_pos.mpr h₀).le]
  rw [hsc, inner_smul_left, norm_mul, RCLike.norm_conj, Complex.norm_real,
    Real.norm_of_nonneg (inv_pos.mpr h₀).le, inv_mul_le_iff₀ h₀, mul_add] at hv
  have hx : (⟪x - Y Ω,x⟫_ℂ).re = ‖x - Y Ω‖ ^ 2 + (⟪x - Y Ω,Y Ω⟫_ℂ).re := by
    have he : ⟪x - Y Ω,x⟫_ℂ = ⟪x - Y Ω,(x - Y Ω) + Y Ω⟫_ℂ := by rw [sub_add_cancel]
    rw [he, inner_add_right, Complex.add_re, inner_self_eq_norm_sq_to_K]
    norm_cast
  have hr := (Complex.re_le_norm _).trans hv
  rw [hx, show ‖x - Y Ω‖ * (B * (‖x - Y Ω‖⁻¹ * sight N Ω (x - Y Ω))) = B * sight N Ω (x - Y Ω) by
    field_simp] at hr
  have hq : ‖x - Y Ω‖ * ‖x - Y Ω‖ ≤ ‖x - Y Ω‖ * δ := by
    rw [← sq]
    linarith only [hr,hs]
  exact le_of_mul_le_mul_left hq h₀

/-- A bound by a power of the reading of the unit ball. -/
theorem exists_near_of_power (hc : Cyclic N.commutant Ω) (hΩ : ‖Ω‖ ≤ 1) {K σ δ : ℝ} (hK : 0 < K)
    (hσ : 0 < σ) (hδ : 0 < δ) (h : ∀ v, ‖v‖ ≤ 1 → ‖⟪v,x⟫_ℂ‖ ≤ K * sight N Ω v ^ σ) :
    ∃ Y ∈ N, ‖Y‖ ≤ K * (K/δ) ^ (1/σ) ∧ ‖x - Y Ω‖ ≤ δ := by
  refine exists_near hc (by positivity) fun v hv => (h v hv).trans ?_
  have hs := sight_nonneg N Ω v
  have hs' : sight N Ω v ≤ 1 := by
    have : Nonempty {Y : H →L[ℂ] H // Y ∈ N ∧ ‖Y‖ ≤ 1} := ⟨⟨0,zero_mem N,by simp⟩⟩
    refine ciSup_le fun Y => (norm_inner_le_norm _ _).trans ?_
    refine (mul_le_mul hv ((Y.val.le_of_opNorm_le Y.property.2 Ω).trans (by rwa [one_mul]))
      (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  rcases le_or_gt (K * sight N Ω v ^ σ) δ with hl | hl
  · exact hl.trans (le_add_of_nonneg_right (by positivity))
  have h₁ : 1 ≤ K/δ * sight N Ω v ^ σ := by
    rw [div_mul_eq_mul_div, one_le_div hδ]
    exact hl.le
  have h₂ := Real.one_le_rpow h₁ (one_div_pos.mpr hσ).le
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hs, mul_one_div_cancel hσ.ne',
    Real.rpow_one] at h₂
  calc K * sight N Ω v ^ σ ≤ K * 1 := by
        gcongr
        exact Real.rpow_le_one hs hs' hσ.le
    _ ≤ K * ((K/δ) ^ (1/σ) * sight N Ω v) := by gcongr
    _ = K * (K/δ) ^ (1/σ) * sight N Ω v := (mul_assoc _ _ _).symm
    _ ≤ _ := le_add_of_nonneg_left hδ.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
