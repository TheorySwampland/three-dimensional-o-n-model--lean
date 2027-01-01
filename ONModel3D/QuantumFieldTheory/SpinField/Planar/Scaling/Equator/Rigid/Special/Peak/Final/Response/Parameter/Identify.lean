module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Parameter.Arrow
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Identify the two-input reader with the original physical numerator,
including exactly the square of the sample amplitude. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Critical NonGaussian MeasureTheory Stress.Fixed Real Set
open Equator.Quiet.Profile.Insertion (Frame cut cut_zero cut_one cut_compact cut_mem cut_smooth)
open Equator.Quiet.Profile (codim gain)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Source.Insertion (cov coefficient point_bounded)
open Response (Family Smooth)
open scoped Topology ContDiff

namespace Parameter

variable {F : Frame} {w : Window} {a u v : ℝ} {z : Site}
    {Ω f g : Point 2 → ℝ} {J : Site → ℝ} {i : Fin 3}

open Source.Expansion (affine)
open Moment.Endpoint (Mode Active)

variable {b d : State w} {t p K A C : ℝ}

open Interpolate (Controlled)
open Source.Expansion (Series)

variable {n : ℕ} {x y c : Point 2} {L H : ℝ}

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] {m : ℕ}

variable {Ω₀ : E → Point 2 → ℝ} {q : E → Point 2 → ℝ}
    {r : E} {hν : IsFreeBoundaryState betaChi F.ν}



theorem arrow_input (hν : IsFreeBoundaryState betaChi F.ν) (a : ℝ)
    (hq : Family q) (r t : E) (hf : 0 < w.f) (he : w.f ≤ w.L) :
    input w (arrow hν w a hq r t) = F.source (cut w.f) (q t) :=
  input_start F w (q t) (hq.spatial t) hν hf he

theorem arrow_leg (hν : IsFreeBoundaryState betaChi F.ν) (a u : ℝ) (hq : Family q)
    (r t : E) (hf : 0 < w.f) (he : w.f ≤ w.L)
    (z : Site) (hz : ‖F.position z‖ ≤ extent w) :
    leg F w a u z (q r) (arrow hν w a hq r t) =
      Source.Cloud.leg F a u z (F.source (cut w.f) (q t)) (q t) := by
  have hg : (arrow hν w a hq r t).2 (pin w (F.position z)) =
      (codim F.ν (F.t + q t (F.position z)) - codim F.ν (F.t + q r (F.position z))) / a := by
    change gap F a (q r (pin w (F.position z)).val) (q t (pin w (F.position z)).val) = _
    rw [pin_mem hz,gap,div_eq_inv_mul]
  rw [leg_eq hg,arrow_input hν a hq r t hf he]

theorem identify (hν : IsFreeBoundaryState betaChi F.ν) (h : ContDiff ℝ ∞ (Function.uncurry Ω₀))
    (g : Response.Signal) (ha : 0 < a) (hf : 0 < w.f) (he : w.f ≤ w.L)
    (r : E × ℝ) (J : Site → ℝ) (i : Fin 3) :
    pure F w Ω₀ g J i = a^2 • (reader F w a (path Ω₀ g r) J i ∘
      arrow hν w a (path_family h g) r) := by
  have hq := path_family h g
  funext t
  rw [pure,Pi.smul_apply,smul_eq_mul,Function.comp_apply,reader,Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hz : ‖F.position z‖ ≤ extent w
  · rw [arrow_leg hν a _ hq _ _ hf he _ (by simpa only [Frame.position_zero,norm_zero] using (extent_pos w).le),
      arrow_leg hν a _ hq _ _ hf he _ hz,arrow_input hν a hq _ _ hf he,
      ← Source.Cloud.pair_leg,responsePath]
    field_simp
  have ht := (le_max_right 1 (4*w.L)).trans (not_le.mp hz).le
  simp only [Source.Insertion.coefficient,cut_zero (hf.trans_le he) ht,mul_zero,zero_mul]

theorem arrow_field (hν : IsFreeBoundaryState betaChi F.ν) (a : ℝ)
    (hq : Family q) (r : E) (v : Fin n → E) (hf : 0 < w.f) (he : w.f ≤ w.L)
    (y : Point 2) :
    input w (iteratedFDeriv ℝ n (arrow hν w a hq r) r v) y =
      cut w.f y * iteratedFDeriv ℝ n (flux F ∘ fun t => q t y) r v := by
  rw [input,proj_first]
  rcases le_total ‖y‖ (4*w.f) with hy|hy
  · rw [pin_mem (hy.trans ((mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 4)).trans
      (le_max_right ..)))]
  rw [cut_zero hf hy,zero_mul,zero_mul]

end Parameter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
