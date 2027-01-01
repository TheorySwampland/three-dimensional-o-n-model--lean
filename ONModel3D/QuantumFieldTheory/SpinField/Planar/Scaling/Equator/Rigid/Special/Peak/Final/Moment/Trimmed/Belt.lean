module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Trimmed.Target
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Trim.Integral
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Both physical readings may be split at identical annular
radii. Only the part inside the spatial cutoff uses cancellation
between the two lattice fields. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Critical NonGaussian Real Set Stress.Fixed
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion (Frame)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Source.Lattice (Window)


namespace Trimmed

open Source.Expansion (Series)
open Interpolate (Controlled Increment)
open Equator.Quiet.Profile.Insertion (CompactSource)
open QFTInfra.Foundation (Point)

variable {F : Frame} {w v : Window} {f f' g ω : Point 2 → ℝ} {J : Site → ℝ}
    {i : Fin 3} {a C K p D : ℝ}
open Source.Expansion (affine)
open Source.Insertion (coefficient)
open Equator.Quiet.Profile.Insertion (cut cut_one cut_zero)

variable {R E ℓ M H U Z α L q B l e : ℝ} {z : Site} {n j m k : ℕ}
    {c x : Point 2}

def term (F : Frame) (w : Window) (i : Fin 3) (T : Site → ℝ) (z : Site) :=
  coefficient F w.a w.L i z * T z

def between (F : Frame) (w : Window) (i : Fin 3) (T : Site → ℝ) (R : ℝ) :=
  ∑ z ∈ Trim.belt F w i R⁻¹ R, term F w i T z

theorem split (hR : 1 ≤ R) (F : Frame) (w : Window) (T : Site → ℝ) (i : Fin 3) :
    Trim.integral F w 1 i T =
      between F w i T R + Trim.integral F w (Trim.early F R⁻¹ 1) i T +
        Trim.integral F w (Trim.late F R 1) i T := by
  rw [Trim.split (d := R⁻¹) (R := R) ((inv_le_one_of_one_le₀ hR).trans hR)]
  simp only [between,term,Pi.one_apply,one_mul]

theorem common (hl : 0 < ℓ) (hw : ℓ ≤ w.L) (hz : ‖F.position z‖ ≤ ℓ) (i : Fin 3) :
    coefficient F w.a w.L i z = coefficient F w.a ℓ i z := by
  rw [Source.Insertion.coefficient,Source.Insertion.coefficient,cut_one (hl.trans_le hw) (hz.trans hw),cut_one hl hz]

theorem contains (hl : 0 < ℓ) (hw : ℓ ≤ w.L) (hr : ‖F.position z‖ ≤ ℓ) :
    z ∈ box (F.extent w.L) := by
  have hp := hl.trans_le hw
  rw [Frame.position_norm,div_le_iff₀ (exp_pos _)] at hr
  rw [mem_box_norm,Frame.extent]
  exact hr.trans ((mul_le_mul_of_nonneg_right hw (exp_pos F.t).le).trans
    ((le_mul_of_one_le_left (by positivity) (by norm_num : (1:ℝ) ≤ 8)).trans (Nat.le_ceil _)))

theorem same (hl : 0 < ℓ) (hw : ℓ ≤ w.L) (F : Frame) (R : ℝ) (i : Fin 3) :
    (Trim.belt F w i R⁻¹ R).filter (fun z => ‖F.position z‖ ≤ ℓ) =
      (Trim.belt F (shrink w ℓ) i R⁻¹ R).filter (fun z => ‖F.position z‖ ≤ ℓ) := by
  ext z
  by_cases hz : ‖F.position z‖ ≤ ℓ
  · simp only [Finset.mem_filter,hz,and_true,Trim.belt,Trim.useAt,
      contains hl hw hz,contains (w := shrink w ℓ) hl le_rfl hz,true_and]
    rw [common hl hw hz]
    rfl
  simp only [Finset.mem_filter,hz,and_false]

theorem piece {T : Site → ℝ} {P : Site → Prop} [DecidablePred P]
    (hr : 1 ≤ R*exp F.t) (hc : 0 ≤ C)
    (h : ∀ z, Trim.useAt F w i R⁻¹ R z → P z → |T z| ≤ C) :
    |∑ z ∈ (Trim.belt F w i R⁻¹ R).filter P, term F w i T z| ≤ 27*9^3*R^4*C := by
  classical
  have hp : 0 < R := pos_of_mul_pos_left (one_pos.trans_le hr) (exp_pos _).le
  refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum
    (g := fun _ => (exp F.t ^ 3)⁻¹*R*C) ?_).trans ?_)
  · intro z hz
    obtain ⟨hu,hz⟩ := Finset.mem_filter.mp hz
    have hs := (Finset.mem_filter.mp hu).2
    have hw := Trim.weight_le (J := fun _ => 1) hs (by norm_num)
    rw [one_mul] at hw
    rw [term,abs_mul]
    exact mul_le_mul hw (h z hs hz) (abs_nonneg _) (by positivity)
  rw [Finset.sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_filter_le ..))
    (by positivity)).trans (Trim.volume_budget hr w i R⁻¹ hc)

end Trimmed
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
