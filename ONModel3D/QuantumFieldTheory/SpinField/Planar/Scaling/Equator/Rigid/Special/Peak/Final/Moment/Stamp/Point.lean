module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Stamp.Aperture
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Parameter.Drift
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The normalized first derivative is the scalar mark in any unit.
The same visit at unit one recovers the original packet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Stamp

open Real Set Metric Critical NonGaussian Stress.Fixed MeasureTheory Filter
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion (Frame cut cut_zero cut_smooth cut_compact CompactSource PositiveSource)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open QFTInfra.Foundation (Point radius)
open Source.Lattice (Window)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {G : Primitive.Control}
    {F : Frame} {w : Window} {A B C D K R L m a q p l M H ρ : ℝ}
    {Y : Shell F.ν A G} {ω f g : Point 2 → ℝ} {c x y z : Point 2}


open Offset (widen)
variable {J : Site → ℝ} {v : ℝ} {i : Fin 3}

variable {T e ε P d κ : ℝ} {n : ℕ} {r : Rates}

variable {μ σ Λ C₀ δ : ℝ}

theorem one_shift (r : Rates) (M : ℝ) :
    shifted r M 1 = band r M := by
  rw [← changed_unit one_pos,changed_eq ⟨one_pos,le_rfl⟩]
  simp only [Unit.window,div_one]

theorem one_packet
    (h : Packet (Unit.frame F 1) Y (shifted r M 1) (M/2) (Unit.total a 1 p)
      q p C (small r M 1)) :
    Packet F Y (band r M) (M/2) a q p C (band r M).v := by
  rw [one_shift] at h
  unfold Unit.frame Unit.total Unit.stretch small at h
  rw [log_one,add_zero,div_one,one_pow,one_pow,one_smul,one_smul,zero_div,sub_zero,
    abs_zero,mul_zero,exp_zero,mul_one] at h
  exact h

theorem drift (hν : IsFreeBoundaryState betaChi F.ν)
    (ha : 0 < a) (hd : Parameter.DriftBound F a M C (2*p) 1) :
    Drift F M a p C := by
  intro t ht
  have hi := hd t ht 1 (by decide) le_rfl
  rw [Parameter.gap_iterate hν a t 0,iteratedDeriv_zero,abs_mul,
    abs_of_pos (inv_pos.mpr ha),inv_mul_le_iff₀ ha] at hi
  exact hi.trans_eq (by ring)

theorem one_drift (h : Drift (Unit.frame F 1) M (Unit.total a 1 p) p C) :
    Drift F M a p C := by
  simpa only [Unit.frame,Unit.total,Unit.stretch,log_one,add_zero,div_one,one_pow,
    one_smul,abs_zero,mul_zero,exp_zero,mul_one] using h

theorem larger (h : Packet F Y w M a q p C l) (hd : C ≤ D) :
    Packet F Y w M a q p D l := by
  obtain ⟨u,h₁,h₂⟩ := h.common
  exact {h with budget := h.budget.trans hd,common := ⟨u,cost_mono h₁ hd,h₂⟩}

theorem larger_drift (h : Drift F M a p C) (ha : 0 < a) (hd : C ≤ D) :
    Drift F M a p D :=
  fun t ht => (h t ht).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hd ha.le) (exp_pos _).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Stamp
end
