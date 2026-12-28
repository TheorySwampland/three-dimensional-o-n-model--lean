module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Front.Radial
public import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! On logarithmic scales the area factor is exactly r². The added
strip stays fixed throughout the sweep. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Front

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot.Step.Apron (tube' W window_tube' window_W)
open UniqueCFT.Entropy.Sweep.Inner
open Arm.Slot (charge)

variable {L M : ℝ} {S : Finset Sweep.Site → ℝ}

theorem W_upper (N L : ℝ) (z : ℂ) (hz : z ∈ W N L) : 0 ≤ z.im := hz.2.2.1

theorem W_disjoint {r : ℝ} (hr : 0 < r) (N L : ℝ) : Disjoint (tube' r L) (W N L) :=
  disjoint_left.mpr fun _ hz hu => ((time_lt hr L).mp hz).1.not_ge (W_upper N L _ hu)

theorem log_image (s T : ℝ) :
    (fun u => exp (s+u)) '' Ioo 0 T = Ioo (exp s) (exp (s+T)) := by
  ext r
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact ⟨exp_lt_exp.mpr (lt_add_of_pos_right _ hu.1),
      exp_lt_exp.mpr (add_lt_add_right hu.2 _)⟩
  intro hr
  have he := exp_log ((exp_pos s).trans hr.1)
  refine ⟨log r-s,?_,by simp only [add_sub_cancel,he]⟩
  have hl := exp_lt_exp.mp (hr.1.trans_eq he.symm)
  have hu := exp_lt_exp.mp (he.trans_lt hr.2)
  exact ⟨sub_pos.mpr hl,by linarith only [hu]⟩

theorem log_integral (s T : ℝ) (f : ℝ → ℝ) :
    (∫ r in Ioo (exp s) (exp (s+T)), r * f r) =
      ∫ u in Ioc 0 T, exp (s+u)^2 * f (exp (s+u)) := by
  have hd (u : ℝ) (_ : u ∈ Ioo 0 T) :
      HasDerivWithinAt (fun v => exp (s+v)) (exp (s+u)) (Ioo 0 T) u := by
    simpa only [id_eq,mul_one] using
      ((hasDerivAt_id u).const_add s).exp.hasDerivWithinAt (s := Ioo 0 T)
  have hi : InjOn (fun u => exp (s+u)) (Ioo 0 T) :=
    fun _ _ _ _ h => add_left_cancel (exp_injective h)
  rw [integral_Ioc_eq_integral_Ioo,← log_image,integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioo hd hi]
  simp only [smul_eq_mul,abs_of_pos (exp_pos _),sq,mul_assoc]

theorem log_bill (hs : StripEntropy S M) (hL : 0 ≤ L) (s T : ℝ) :
    (∫ u in Ioc 0 T, exp (s+u)^2 * bill S (W (exp s) L) L (exp (s+u))) ≤
      charge S (W (exp s) L) (tube' (exp s) L)
        (tube' (exp (s+T)) L \ tube' (exp s) L) := by
  rw [← log_integral s T (bill S (W (exp s) L) L)]
  exact radial hs hL (exp_pos _) (window_W ..) (W_disjoint (exp_pos _) ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe.Front
end
