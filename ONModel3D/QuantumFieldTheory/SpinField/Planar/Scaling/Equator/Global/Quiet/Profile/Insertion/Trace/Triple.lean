module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Trace.Bound
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A free lattice reading away from the two bare spins is
estimated in a third box. The denominator cancels both spin prices. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame

open NonGaussian Real MeasureTheory Stress.Fixed Stress.Fixed.Construction
open QFTInfra.LatticeMaximalCorrelation (shift translate)
open Selection.Observation.Estimate.Single (spin spin_local)
open Window.Ramp.Budget.Plan.Scale (leg leg_pos)

variable {F : Frame} {w z : Site} {n : ℕ} {D J U u L : ℝ} {X : Observable}

theorem Reference.triple (h : F.Reference w n J)
    (E : Count.Estimate F.ν) (hc : Gap.Compact.ProductControl F.ν D) (hD : 0 < D)
    (hz : 10 * ((n:ℝ)+n) < ‖z‖) (hw : 10 * ((n:ℝ)+n) < ‖z-w‖)
    (hx : IsBoundedObservable X) (hs : DependsOn X (box n : Set Site))
    (hu : prediction X n ≤ U) :
    |F.traceRatio w (shift z X)| ≤ D^3 * E.B^2 * J * U := by
  have ho : Gap.Compact.ApartAt ![z,(0:Site),w] (fun _ => n) := by
    have ha := h.apart
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · change _ < dist z 0
      rwa [dist_zero_right]
    · change _ < dist z w
      rwa [dist_eq_norm]
    · change _ < dist 0 z
      rwa [dist_zero_left]
    · exact (hij rfl).elim
    · change _ < dist 0 w
      rwa [dist_zero_left]
    · change _ < dist w z
      rwa [dist_comm,dist_eq_norm]
    · change _ < dist w 0
      rwa [dist_zero_right]
    · exact (hij rfl).elim
  have hi : IsBoundedObservable (spin 0) := coordinate_bounded 0 0
  have hb : ∀ i, IsBoundedObservable (![X,spin 0,spin 0] i) := by
    intro i
    fin_cases i
    · exact hx
    · exact hi
    · exact hi
  have ht : ∀ i, DependsOn (![X,spin 0,spin 0] i) (box n : Set Site) := by
    intro i
    fin_cases i
    · exact hs
    · exact (spin_local n).support 0
    · exact (spin_local n).support 0
  have he : Transfer.productWord F.ν ![X,spin 0,spin 0] ![z,0,w] =
      ∫ σ, (shift z X * traceWord w) σ ∂F.ν.toMeasure := by
    have hm (σ : SpinConfiguration 2) : QFTInfra.LatticeMaximalCorrelation.translate 0 σ = σ := by funext x; simp [QFTInfra.LatticeMaximalCorrelation.translate]
    simp only [Transfer.productWord,Fin.prod_univ_three,Matrix.cons_val_zero,
      Matrix.cons_val_one,Matrix.cons_val_two,hm,mul_assoc]
    rfl
  have hp := hc (fun _ => h.large) ho hb ht
  rw [he,Fin.prod_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] at hp
  have hU := (prediction_nonneg ..).trans hu
  have hB := E.positive
  have hm := pow_le_pow_left₀ (prediction_nonneg ..) (E.predict n (by have := h.large; omega) 0) 2
  rw [mul_pow] at hm
  rw [traceRatio,abs_div,abs_of_pos h.positive,div_le_iff₀ h.positive]
  refine hp.trans ?_
  change D^3 * (prediction X n * prediction (spin 0) n * prediction (spin 0) n) ≤ _
  rw [mul_assoc (prediction X n),← sq]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul hu hm (sq_nonneg _) hU)
    (pow_nonneg hD.le 3)).trans ?_
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left h.price
    (show 0 ≤ D^3 * E.B^2 * U by positivity)).trans_eq (by ring))
  exact le_of_eq (by ring)

theorem traceWeight_apart (hu : 0 < u) (hR : 128 ≤ u*exp F.t)
    (hw : 8*u ≤ ‖F.position w‖) (hz : F.traceWeight L u w z ≠ 0) :
    let n := Count.inner (exp F.t) u
    10 * ((n:ℝ)+n) < ‖z‖ ∧ 10 * ((n:ℝ)+n) < ‖z-w‖ := by
  have h₁ : u < ‖F.position z‖ := by
    by_contra! h
    have ha : 4*u ≤ ‖F.position z - F.position w‖ := by
      rw [norm_sub_rev]
      linarith only [h,hw,hu,norm_le_norm_sub_add (F.position w) (F.position z)]
    exact hz (by rw [traceWeight,cut_one hu h,cut_zero hu ha,sub_self,sub_zero,mul_zero])
  have h₂ : u < ‖F.position z - F.position w‖ := by
    by_contra! h
    have ha : 4*u ≤ ‖F.position z‖ := by
      rw [norm_sub_rev] at h
      linarith only [h,hw,hu,norm_le_norm_sub_add (F.position w) (F.position z)]
    exact hz (by rw [traceWeight,cut_one hu h,cut_zero hu ha,sub_zero,sub_self,mul_zero])
  rw [position_norm,lt_div_iff₀ (exp_pos _)] at h₁
  rw [← position_sub,position_norm,lt_div_iff₀ (exp_pos _)] at h₂
  have h₃ := (Count.inner_bounds hR).2.1
  exact ⟨by linarith only [h₃,hR,h₁],by linarith only [h₃,hR,h₂]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame
