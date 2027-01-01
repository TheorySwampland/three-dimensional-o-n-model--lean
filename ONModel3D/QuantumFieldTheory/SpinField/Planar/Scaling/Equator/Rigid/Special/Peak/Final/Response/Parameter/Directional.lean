module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Parameter.Accept
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Parameter.Normalize
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Charge the full mixed derivative with a product of the directional
costs. The interpolation constant is independent of the inputs. -/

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


theorem Diagonal.bound {R : State w → ℝ} (h : Diagonal w L c x b R n C)
    (hr : ContDiff ℝ ∞ R) (hf : 0 < w.f) (hL : 1 ≤ L)
    (v : Fin n → State w) (hv : ∀ i, Grade w c (v i) K) (hK : 0 < K) :
    |iteratedFDeriv ℝ n R b v| ≤ (32*((n:ℝ)+1)*K)^n * (2^n * (2^n * (2^n*C))) := by
  let Z := 32*((n:ℝ)+1)*K
  let u := fun i => Z⁻¹ • v i
  have hZ : 0 < Z := by unfold Z; positivity
  have ht := h.mixed hr (fun i => plus (u i)) (fun i => plus (-u i)) Z
    (fun j k => (normalize_parts hv hK j k).1.accept hf hL (normalize_parts hv hK j k).2 x)
  simpa only [split_dir,u,smul_inv_smul₀ hZ.ne',abs_of_pos hZ] using ht

theorem derivatives (n : ℕ) (hn : 0 < n) (hp : 0 < p) (hK : 0 ≤ K) :
    ∃ H ≥ (1:ℝ), ∀ {w : Window} {L : ℝ} {c x : Point 2} {b : State w}
      {R : State w → ℝ} {F : Frame} {C : ℝ}, Arcs w L c x b R F K p C →
      0 < w.f → 1 ≤ L → ∀ A > (0:ℝ), ∀ v : Fin n → State w, (∀ i, Grade w c (v i) A) →
        |iteratedFDeriv ℝ n R b v| ≤ H*A^n*C := by
  obtain ⟨T,hT,ht⟩ := diagonal n hn hp hK
  have hh : 1 ≤ 32*((n:ℝ)+1) := one_le_mul_of_one_le_of_one_le (by norm_num)
    (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have hu : 1 ≤ (2:ℝ)^n := one_le_pow₀ one_le_two
  refine ⟨(32*((n:ℝ)+1))^n*(2^n*(2^n*(2^n*T))),one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ hh) (one_le_mul_of_one_le_of_one_le hu
      (one_le_mul_of_one_le_of_one_le hu (one_le_mul_of_one_le_of_one_le hu hT))),?_⟩
  intro w L c x b R F C h hf hL A hA v hv
  exact ((ht h).bound h.smooth hf hL v hv hA).trans_eq (by rw [mul_pow]; ring)

end Parameter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
