module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pole.Grid.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pole.Grid.Capped
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A uniform compact affine approximation of the single-spin response at zero curvature. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pole.Grid

open Critical NonGaussian StatisticalMechanics Filter MeasureTheory Real Set
open Stress.Fixed Stress.Fixed.Gap
open Stress.Fixed.Construction.Response (mesh mesh_val)
open Equator.Quiet.Profile
open Equator.Quiet.Sphere
open QFTInfra.Foundation (Point)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {a b c : Site → ℝ} {Λ Ω : Finset Site} {i j : Site} {t B C L : ℝ}

variable {X : Observable}


variable {A R s : ℝ}

theorem Shape.loss (hν : IsFreeBoundaryState betaChi ν) (g : Shape ν t A C)
    (hC : 1 ≤ C) (hB : 1 ≤ B) (hR : 1 ≤ R) (hs : 0 < s)
    (hr : speed C B * R^5 * s ≤ 1) (hR' : 0 < R) :
    let q := coeff ν t (front hν t le_rfl hR')
    let b := coeff ν t (front hν t hs.le hR')
    Loss q (factor B R • q) b (jet t A q) s (speed C B * R^5 * s) := by
  intro q b
  let r := speed C B * R^5 * s
  have hsp := zero_lt_one.trans_le (one_le_speed hC hB)
  have hp : 0 < r := by unfold r; positivity
  have hv : s*R^2 ≤ r := by
    rw [show s*R^2 = R^2*s by ring]
    exact mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ hR (show 2 ≤ 5 by decide)).trans
      (le_mul_of_one_le_left (by positivity) (one_le_speed hC hB))) hs.le
  have hh := g.step hν hC hR' hs.le (hv.trans hr)
  have hc : Local q := compact (front_window hν le_rfl hR' t).1 _ _
  have hq : 0 ≤ q := coeff_nonneg (front_window hν le_rfl hR' t) _ _
  refine ⟨hc,hc.smul _,compact (front_window hν hs.le hR' t).1 _ _,hc.jet _ _,hq,
    smul_nonneg (factor_pos hB hR).le hq,sub_nonneg.mp (fun i => (hh i).1.1),
      ⟨hp,hr⟩,fun i => (hh i).1.2.trans_eq ?_,fun i => (hh i).2.trans ?_⟩
  · rw [Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,← mul_assoc _ (factor B R),speed_factor C hB hR]
  · rw [Pi.smul_apply,smul_eq_mul,← mul_assoc _ (factor B R)]
    apply mul_le_mul_of_nonneg_right _ (hq i)
    calc
      _ = C*(s*R^2)*(s*R^2) := by ring
      _ ≤ C*(s*R^2)*r := mul_le_mul_of_nonneg_left hv
        (mul_nonneg (zero_le_one.trans hC) (by positivity))
      _ = _ := by rw [← speed_factor C hB hR]; unfold r; ring

theorem compact_bound (hν : IsFreeBoundaryState betaChi ν) :
    ∃ K > (0:ℝ), ∃ R₀ ≥ (1:ℝ), ∃ N : ℕ, ∀ t, N ≤ Equator.Quiet.Profile.width t →
      (∀ l ∈ Icc 0 (log 2), Steady ν (t+l)) →
      ∀ {R : ℝ} (hR : 0 < R), R₀ ≤ R → ∃ d e : ℝ, ∀ {s : ℝ} (hs : 0 < s),
      s*R^80 ≤ 1 →
        |center ν t (coeff ν t (front hν t hs.le hR)) - (d+e*s)| ≤ K*R^16*s^2 := by
  obtain ⟨B,hB,N,hu⟩ := Capped.uniform hν
  obtain ⟨C,hC,h⟩ := shapes hν
  have hv := one_le_speed hC hB
  have hp := zero_lt_one.trans_le hv
  have hb := zero_lt_one.trans_le hB
  have hk := charge_pos hb.le (show 0 < B*2 by positivity)
  refine ⟨charge B (B*2)*speed C B^2,by positivity,speed C B,hv,N,fun t ht hst => ?_⟩
  obtain ⟨A,g⟩ := h t hst
  intro R hR hr
  have hR₁ := hv.trans hr
  let q := coeff ν t (front hν t le_rfl hR)
  obtain ⟨h₁,h₂⟩ := hu ht hR₁ (flat_capped hν t hR)
  refine ⟨center ν t q,slope ν t q (jet t A q),?_⟩
  intro s hs hsmall
  have he : speed C B*R^5*s ≤ 1 := by
    rw [mul_comm _ s]
    refine (mul_le_mul_of_nonneg_left ?_ hs.le).trans hsmall
    exact (mul_le_mul_of_nonneg_right hr (by positivity)).trans
      ((show R*R^5 = R^6 by ring).trans_le (pow_le_pow_right₀ hR₁ (by decide)))
  refine ((g.loss hν hC hB hR₁ hs he hR).center_bound hν hB
    (coeff_nonneg (front_window hν hs.le hR t) _ _) h₁ h₂).trans ?_
  calc
    _ = charge B (B*2)*speed C B^2*R^10*s^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hR₁ (by decide : 10 ≤ 16)) (by positivity)) (sq_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pole.Grid
end
