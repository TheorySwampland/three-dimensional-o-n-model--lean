module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Shell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Charge
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The uniform physical prefactor estimate. Each unit annulus
may be read through an additional relative spatial window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw

open Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile.Insertion (Frame cut)
open Source.Motion
open scoped Topology

variable {t s u h B C A : ℝ} {x y z p : Point 2}

open Source.Gate (Coefficient polynomial polynomial_zero safe safe_eq safe_pos coeff coeff_le
  factor factor_pos)
open Equator.Quiet.Profile.Insertion (cut_one cut_zero cut_smooth)
open scoped ContDiff

namespace Angular

variable {P : Tile} {f g : Point 2 → ℝ} {n : ℕ}

def window (s n : ℝ) (x : Point 2) := Source.Cap.window n (atPoint s x)

def sector (s n R : ℝ) (x : Point 2) := window s n x * shell R x

theorem combine :
    ∃ C > (0:ℝ), ∀ {P B}, Patch P B → ∀ {W : Point 2 → ℝ} {A : ℝ},
      (∀ x : Point 2, ‖x‖ ≤ 1 → Budget (fun v => W (P.source v)) x A) →
      P.AmplitudeBound W (C*A*magnitude P) := by
  obtain ⟨D,hD,hd⟩ := cutoff_uniform
  obtain ⟨K,hK,hk⟩ := factor_uniform
  have hp := zero_lt_one.trans_le hD
  have hq := zero_lt_one.trans_le hK
  refine ⟨2^6*(2^6*D)*K,by positivity,?_⟩
  intro P B e W A h i
  have ha (x : Point 2) (hx : ‖x‖ ≤ 1) :
      Budget (P.amplitude W i) x (2^6*(2^6*D)*K*A*magnitude P) := by
    have hh := ((hd x hx).mul (h x hx)).mul (hk e i x hx)
    exact (show 2^6*(2^6*(D*A)*(magnitude P*K)) =
      2^6*(2^6*D)*K*A*magnitude P by ring) ▸ hh
  exact ⟨(ha 0 (by simp)).smooth,fun x hx => (ha x hx).bound⟩

theorem window_bound :
    ∃ C > (0:ℝ), ∀ {P B}, Patch P B → ∀ n : ℝ,
      P.AmplitudeBound (window P.s n) (C*magnitude P) := by
  obtain ⟨C,hC,h⟩ := combine
  obtain ⟨A,hA,ha⟩ := window_uniform
  exact ⟨C*A,mul_pos hC (zero_lt_one.trans_le hA),fun {_ _} e n => h e (ha e n)⟩

theorem sector_bound :
    ∃ C > (0:ℝ), ∀ {P B}, Patch P B → ∀ {R : ℝ}, 0 < R → ‖P.center‖ ≤ 20*R →
      ∀ n : ℝ, P.AmplitudeBound (sector P.s n R) (C*magnitude P) := by
  obtain ⟨C,hC,h⟩ := combine
  obtain ⟨A,hA,ha⟩ := window_uniform
  obtain ⟨D,hD,hd⟩ := shell_uniform
  have hp := zero_lt_one.trans_le hD
  have hq := zero_lt_one.trans_le hA
  exact ⟨C*(2^6*(A*D)),by positivity,fun {_ _} e {_} hr hc n => h e
    (fun x hx => (ha e n x hx).mul (hd e hr hc x hx))⟩

end Angular

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw
end
