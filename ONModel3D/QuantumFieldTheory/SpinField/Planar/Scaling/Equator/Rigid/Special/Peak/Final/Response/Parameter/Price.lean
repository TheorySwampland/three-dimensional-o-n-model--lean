module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Parameter.Identify
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Deduce mixed response prices from uniform amplitude and direction estimates. -/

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



theorem price (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ)
    (hB : IsBoundedObservable F.A) (h : ContDiff ℝ ∞ (Function.uncurry Ω₀))
    (g : Response.Signal) (ha : 0 < a) (hf : 0 < w.f) (he : w.f ≤ w.L)
    (r : E) (J : Site → ℝ) (i : Fin 3) (hL : 1 ≤ L) (hN : n+1 ≤ m)
    (hH : 1 ≤ H) (hA : 1 ≤ A)
    (hc : ∀ j, 0 < j → j ≤ m → uniformPrice p K j H)
    (hr : Arcs w L c x (start F w (Ω₀ r)
      ((Family.joint h).spatial r) hν)
      (reader F w a (Ω₀ r) J i) F K p C)
    (hg : ∀ j, 0 < j → j ≤ m → ∀ V : Fin j → E × ℝ, (∀ i, ‖V i‖ ≤ 1) →
      Grade w c (iteratedFDeriv ℝ j (arrow hν w a (path_family h g) (r,0)) (r,0) V) A)
    (v : Fin n → E) (hv : ∀ i, ‖v i‖ ≤ 1) :
    |iteratedFDeriv ℝ n (fun y => readWeighted F w (Ω₀ y) g J i) r v| ≤
      a^2 * (orderPrice (n+1) * (H*A^m*C)) := by
  have hh := path_family h g
  let Z := arrow hν w a hh (r,0)
  let R := reader F w a (path Ω₀ g (r,0)) J i
  have hZ : ContDiff ℝ ∞ Z := arrow_smooth hν w a hh _
  have h₀ : path Ω₀ g (r,0) = Ω₀ r := by simp [path]
  have hh' : Arcs w L c x (Z (r,0)) R F K p C := by
    unfold Z R
    rw [arrow_start]
    have hh₀ : start F w (path Ω₀ g (r,0)) (hh.spatial (r,0)) hν =
        start F w (Ω₀ r) ((Family.joint h).spatial r) hν := by
      congr 1
    rw [hh₀,h₀]
    exact hr
  have ht := compose hh' hZ hf hL (Nat.succ_pos _) hN hH hA hc hg
    (directions v) (directions_bound v hv)
  rw [tangent_eq hν hρ hB hf h,derivative _ (pure_smooth hν hρ hB hf h _ _ _),
    identify hν h g ha hf he (r,0)]
  have hs : ContDiffAt ℝ (n+1:ℕ) (R ∘ Z) (r,0) :=
    ((hh'.smooth.comp hZ).of_le (by simp)).contDiffAt
  rw [iteratedFDeriv_const_smul_apply hs,_root_.smul_apply,
    smul_eq_mul,abs_mul,abs_of_nonneg (sq_nonneg a)]
  exact mul_le_mul_of_nonneg_left ht (sq_nonneg a)

end Parameter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
