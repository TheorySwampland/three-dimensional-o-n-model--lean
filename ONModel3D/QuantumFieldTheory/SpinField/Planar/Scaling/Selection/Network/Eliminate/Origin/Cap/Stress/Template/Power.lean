module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Template.Step
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The price of all images of a table decays with the full power of its
radial vector. The vector is needed only down to the inverse of the scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction

open QFTInfra.Foundation QFTInfra.CFT Critical NonGaussian MeasureTheory Filter Metric
open Stress (magneticExtension)
open Stress.Insertion.Radial (UnitRadius flow flow_mul)
open Equator.Rigid (normalizedKernel)
open Mobius Mobius.Table
open scoped Topology

variable {Q : FieldLaw 2} {Δ b t₀ N : ℝ} {Z : Table}

theorem inner_wide {r r' : ℝ} (h : r ≤ r') : Inner (0 : Point 2) r ⊆ Ball 0 r' :=
  fun x (hx : x ∈ Inner (0 : Point 2) r) => lt_of_lt_of_le hx.2 h

theorem clean_stretch {l r : ℝ} (hl : 0 < l) (hZ : Z ∈ Clean (Inner 0 r)) :
    stretch Δ l Z ∈ Clean (Inner 0 (l*r)) := by
  refine clean_mono ?_ (clean_push (fun _ => l^Δ) (fun x _ y _ h => smul_right_injective _ hl.ne' h) hZ)
  rintro _ ⟨x,hx,rfl⟩
  have hx₁ : x ≠ 0 := hx.1
  have hx₂ : radius (x - 0) < r := hx.2
  refine ⟨smul_ne_zero hl.ne' hx₁,?_⟩
  rw [sub_zero] at hx₂ ⊢
  rw [Stress.Geometry.radius_smul hl.le]
  exact mul_lt_mul_of_pos_left hx₂ hl

theorem stretch_back {l : ℝ} {U : Set (Point 2)} (hl : 0 < l) (hZ : Z ∈ Clean U) :
    stretch Δ l (stretch Δ l⁻¹ Z) = Z := by
  rw [stretch,stretch,push_push]
  refine push_id hZ (fun x _ => smul_inv_smul₀ hl.ne' x) fun x _ => ?_
  rw [← Real.mul_rpow (inv_pos.mpr hl).le hl.le,inv_mul_cancel₀ hl.ne',Real.one_rpow]

/-- A table in the frame of a larger ball. -/
theorem Falls.zoom (s : Letter.Packet.Field.Radial.System Q Δ) {l : ℝ} (hl : 1 ≤ l)
    (hZ : Z ∈ Clean (Inner 0 1)) (h : Falls Q Δ b t₀ N Z) :
    Falls Q Δ b (l*t₀) N (l^b • stretch Δ l⁻¹ Z) := by
  intro t ht₀ ht
  have hl' : 0 < l := zero_lt_one.trans_le hl
  have hu : UnitRadius l⁻¹ := ⟨inv_pos.mpr hl',inv_le_one_of_one_le₀ hl⟩
  rw [map_smul,map_smul,state_stretch s.geometry.conformal s.geometry.bounded hu hZ,
    flow_mul s.geometry.conformal s.geometry.bounded ht hu,norm_smul,
    Real.norm_of_nonneg (Real.rpow_nonneg hl'.le b)]
  have h₁ := h (t*l⁻¹) (by
    rw [← div_eq_mul_inv,le_div_iff₀ hl',mul_comm]
    exact ht₀) (ht.mul hu)
  refine (mul_le_mul_of_nonneg_left h₁ (Real.rpow_nonneg hl'.le b)).trans (le_of_eq ?_)
  rw [Real.mul_rpow ht.1.le hu.1.le,Real.inv_rpow hl'.le]
  have := (Real.rpow_pos_of_pos hl' b).ne'
  field_simp

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

/-- Decay of the price of all images. -/
theorem moved_power (hν : IsFreeBoundaryState betaChi ν) (hb : 0 ≤ b) : ∃ C : ℝ, 0 < C ∧
    ∀ {F : LatticeFamily} {p : RealTest} {Q : FieldLaw 2} {Δ : ℝ}, IsRawField F → p ≠ 0 →
      Q ∈ clusterLaws ν F p → Letter.Packet.Field.Radial.System Q Δ →
      ∀ {Z : Table} {M N t₀ : ℝ}, 0 ≤ M → 0 ≤ N → Z ∈ Clean (Inner 0 unit) →
        Moved hν F p Q Δ Z 0 unit M → Falls Q Δ b t₀ N Z →
          ∀ R : ℝ, 8 ≤ R → R*t₀ ≤ 1 → Moved hν F p Q Δ Z 0 (R*unit) (C*(M+N)/R^b) := by
  obtain ⟨K,hK,hstep⟩ := exists_step hν hb
  obtain ⟨C₄,hC₄,h₄⟩ := widen hν
  let B : ℝ := max 4096 (2*K)
  have hB : 4096 ≤ B := le_max_left _ _
  have hBpos : 0 < B := by linarith only [hB]
  have hB₁ : 1 ≤ B := by linarith only [hB]
  have hBb : 0 < B^b := Real.rpow_pos_of_pos hBpos b
  let c := 1 + 4*K^2*B^b
  have hc : 1 ≤ c := by unfold c; linarith only [show 0 ≤ 4*K^2*B^b by positivity]
  refine ⟨C₄ * (8*B)^b * c,by positivity,?_⟩
  intro F p Q Δ hS hp hQ s Z M N t₀ hM hN hZ hmov hdec R hR hRt
  let A := M + 4*K^2*B^b*N
  have hA : 0 ≤ A := by unfold A; positivity
  have hAc : A ≤ c*(M+N) := by
    unfold A c
    have h₁ : 0 ≤ 4*K^2*B^b*M := by positivity
    linarith only [h₁,hN]
  have hZ₁ : Z ∈ Clean (Inner 0 1) := clean_mono (inner_mono (by unfold unit; norm_num)) hZ
  -- one step keeps the constant
  have hkeep : K * (A/B^(b+1) + Real.sqrt (N*A) / B^(b/2)) ≤ A/B^b := by
    have h₁ : K * (A/B^(b+1)) ≤ 1/2 * (A/B^b) := by
      rw [Real.rpow_add_one hBpos.ne',← div_div,mul_div_assoc',div_le_iff₀ hBpos]
      have h₂ : 2*K ≤ B := le_max_right _ _
      have h₃ : 0 ≤ A/B^b := by positivity
      nlinarith only [mul_le_mul_of_nonneg_right h₂ h₃]
    have hroot : B^(b/2) * B^(b/2) = B^b := by rw [← Real.rpow_add hBpos,add_halves]
    have hh : 0 < B^(b/2) := Real.rpow_pos_of_pos hBpos _
    have h₂ : Real.sqrt (N*A) ≤ A/(2*K*B^(b/2)) := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
      rw [div_pow,le_div_iff₀ (by positivity)]
      have h₃ : (2*K*B^(b/2))^2 = 4*K^2*B^b := by rw [← hroot]; ring
      rw [h₃]
      have h₄ : 4*K^2*B^b*N ≤ A := by unfold A; linarith only [hM]
      calc
        _ = (4*K^2*B^b*N)*A := by ring
        _ ≤ A*A := mul_le_mul_of_nonneg_right h₄ hA
        _ = _ := (sq A).symm
    have h₃ : K * (Real.sqrt (N*A) / B^(b/2)) ≤ 1/2 * (A/B^b) := by
      refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h₂ hh.le) hK.le).trans (le_of_eq ?_)
      rw [← hroot]
      field_simp
    linarith only [h₁,h₃,mul_add K (A/B^(b+1)) (Real.sqrt (N*A) / B^(b/2))]
  have hgeo : ∀ k : ℕ, B^k*t₀ ≤ 1 → Moved hν F p Q Δ Z 0 (B^k*unit) (A/(B^k)^b) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [pow_zero,one_mul,Real.one_rpow,div_one]
      exact hmov.mono (by unfold A; linarith only [show 0 ≤ 4*K^2*B^b*N by positivity])
    | succ k ih =>
      intro hk
      have hl : 1 ≤ B^k := one_le_pow₀ hB₁
      have hl' : 0 < B^k := zero_lt_one.trans_le hl
      have hlb : 0 < (B^k)^b := Real.rpow_pos_of_pos hl' b
      have hkt : B^k*t₀ ≤ B⁻¹ := by
        rw [← one_div,le_div_iff₀ hBpos]
        exact (le_of_eq (by rw [pow_succ]; ring)).trans hk
      have hprev := ih (hkt.trans (inv_le_one_of_one_le₀ hB₁))
      let Y := (B^k)^b • stretch Δ (B^k)⁻¹ Z
      have hs₁ : stretch Δ (B^k)⁻¹ Z ∈ Clean (Inner 0 unit) :=
        clean_mono (inner_mono (mul_le_of_le_one_left unit_pos.le (inv_le_one_of_one_le₀ hl)))
          (clean_stretch (inv_pos.mpr hl') hZ)
      have hY : Y ∈ Clean (Inner 0 unit) := Submodule.smul_mem _ _ hs₁
      have hball : Z ∈ Clean (Ball 0 (B^k*unit)) := clean_mono (inner_wide
        (le_mul_of_one_le_left unit_pos.le hl)) hZ
      have hYm : Moved hν F p Q Δ Y 0 unit A := by
        have h₁ := (hprev.zoom (v := 0) (inv_pos.mpr hl') hball).smul ((B^k)^b)
        rw [zoom_zero,smul_zero,add_zero,inv_mul_cancel_left₀ hl'.ne',abs_of_pos hlb,
          mul_div_cancel₀ A hlb.ne'] at h₁
        exact h₁
      have hnext := (hstep hS hp hQ s hB hkt hA hN hY hYm (hdec.zoom s hl hZ₁)).mono hkeep
      have h₂ := (hnext.zoom (v := 0) hl' (clean_mono (inner_wide
        (le_mul_of_one_le_left unit_pos.le hB₁)) hY)).smul ((B^k)^b)⁻¹
      have hback : ((B^k)^b)⁻¹ • Table.zoom Δ 0 (B^k) Y = Z := by
        rw [zoom_zero]
        unfold Y
        rw [map_smul,stretch_back hl' hZ,inv_smul_smul₀ hlb.ne']
      rw [hback,smul_zero,add_zero,abs_of_pos (inv_pos.mpr hlb),← mul_assoc,← pow_succ] at h₂
      convert h₂ using 1
      rw [pow_succ,Real.mul_rpow hl'.le hBpos.le]
      field_simp
  obtain ⟨k,hk₁,hk₂⟩ := exists_nat_pow_near (show 1 ≤ R/8 by linarith only [hR]) (by linarith only [hB] : 1 < B)
  have hl : 0 < B^k := pow_pos hBpos k
  have hRpos : 0 < R := by linarith only [hR]
  have hkR : 8*B^k ≤ R := by linarith only [hk₁]
  have hprice := hgeo k (by
    by_cases ht : 0 ≤ t₀
    · exact (mul_le_mul_of_nonneg_right (by linarith only [hkR,hl]) ht).trans hRt
    exact (mul_nonpos_of_nonneg_of_nonpos hl.le (not_le.mp ht).le).trans zero_le_one)
  intro h h₀ hf
  have hw : 0 < h.weight 0 := Motion.weight_pos hf.center
  have hsmall : B^k*unit ≤ R*unit := mul_le_mul_of_nonneg_right (by linarith only [hkR,hl]) unit_pos.le
  have hu : 0 < B^k*unit := mul_pos hl unit_pos
  have hf₁ : Far h 0 (B^k*unit) 1024 := hf.relax hu (by norm_num) (mul_le_mul_of_nonneg_left hsmall (by norm_num))
  have hf₂ : Far h 0 (B^k*unit) 64 := hf₁.relax hu le_rfl (by linarith only [hu])
  have hball : Z ∈ Clean (Ball 0 (B^k*unit)) := clean_mono (inner_wide
    (le_mul_of_one_le_left unit_pos.le (one_le_pow₀ hB₁))) hZ
  refine (h₄ hQ (mul_pos two_pos (mul_pos hw hu)) ?_ (act_inside h hball hf₂ h₀) (hprice h h₀ hf₁)).mono ?_
  · have h₁ := mul_pos (mul_pos hw unit_pos) hl
    have h₂ := mul_le_mul_of_nonneg_left hkR (mul_pos hw unit_pos).le
    linarith only [h₁,h₂]
  have hRb : 0 < R^b := Real.rpow_pos_of_pos hRpos b
  have hlb : 0 < (B^k)^b := Real.rpow_pos_of_pos hl b
  have h₅ : R^b ≤ (8*B)^b * (B^k)^b := by
    rw [← Real.mul_rpow (by positivity) hl.le]
    refine Real.rpow_le_rpow hRpos.le ?_ hb
    rw [pow_succ] at hk₂
    linarith only [hk₂]
  rw [le_div_iff₀ hRb]
  calc
    _ ≤ C₄*(A/(B^k)^b) * ((8*B)^b * (B^k)^b) := mul_le_mul_of_nonneg_left h₅ (by positivity)
    _ = C₄*(8*B)^b*A := by field_simp
    _ ≤ C₄*(8*B)^b*(c*(M+N)) := mul_le_mul_of_nonneg_left hAc (by positivity)
    _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction
end
