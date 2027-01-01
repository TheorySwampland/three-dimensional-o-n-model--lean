module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.UnitPrice.Ready
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Chart.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Chart.Calibration
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Direction.Signed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Distance.Setting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pass the diluted nonnegative direction through the spatial moment estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Critical NonGaussian MeasureTheory Stress.Fixed
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource cut)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Source.Lattice (Window)
open Source.Expansion (affine)
open Moment.Trial (Resources Envelope Tails schedule)
open QFTInfra.Foundation (Point)

namespace UnitPrice

variable {ν : Construction.Mesh.Grid.Law}
    {F : Frame} {w : Window} {f g b ω : Point 2 → ℝ} {x c : Point 2}
    {J : Site → ℝ} {i : Fin 3} {M a q p D l B C K X U E A H V Y L R d t β σ α ρ m e : ℝ}
    {G : Primitive.Control} {S : Shell F.ν B G} {n : ℕ}

variable {C₀ K₀ : ℝ}

theorem expense (ha : 1 ≤ A) (hr : ρ ∈ Ioc (0:ℝ) 1) (hp : 0 < p) (hl : 1 ≤ L)
    (hs : 1 ≤ K₀) (ht₀ : 1 ≤ C₀) (hk : K₀*Chart.expense A 1^C₀ ≤ K) (hc : 6*C₀ ≤ C) :
    K₀*Chart.expense A L^C₀ ≤ light K C p ρ L := by
  have ht := Chart.expense_one ha (le_refl 1)
  have h₀ : 1 ≤ K := (one_le_mul_of_one_le_of_one_le hs
    (one_le_rpow ht (zero_le_one.trans ht₀))).trans hk
  have he : Chart.expense A L = Chart.expense A 1 * L^(6:ℝ) := by
    rw [show (6:ℝ) = (6:ℕ) by norm_num,rpow_natCast]
    unfold Chart.expense
    ring
  have hb := (rpow_zero ρ).symm.trans_le
    (rpow_le_rpow_of_exponent_ge hr.1 hr.2 (by linarith only [hp] : -2*p ≤ 0))
  rw [he,mul_rpow (zero_le_one.trans ht) (by positivity),
    ← rpow_mul (zero_le_one.trans hl),← mul_assoc]
  exact (mul_le_mul hk (rpow_le_rpow_of_exponent_le hl hc) (by positivity)
    (by positivity)).trans (le_mul_of_one_le_right (by positivity) hb)

theorem apply_dilution (ho : Optics.Constants F.ν A) (hb : Chart.plain A+1 ≤ B)
    (hσ : S.σ ≤ 1/8) (h : Packet F S w M a q p D l)
    (hs : Widths w G S.μ e m M) (hm : 5 ≤ m) (he : 12*e ≤ 1)
    (hh : β ∈ Ioc (0:ℝ) (1/2)) (hi : 4*p ≤ β/2)
    (hw : 1 ≤ K₀) (hu : 1 ≤ C₀) (hk : K₀*Chart.expense A 1^C₀ ≤ K)
    (hc : 6*C₀ ≤ C) (hd : Distance.Complete F w a B S.σ β K₀ C₀) :
    Dilute F w a m p K C D β := by
  intro ρ L c x u ω g s hg hn t ht
  have hv := Chart.tail_mem u.size c x
  have hx := Chart.perturb ho s u h.test hb (hg.shrink ⟨hv.1.le,hv.2⟩)
    (show 0 ≤ Chart.tail L c x • g from fun y => mul_nonneg hv.1.le (hn y))
  have ht₀ := Chart.geometry ho s u h.test ht hg hσ
  have hx' : depth c ≤ w.L := by
    refine le_trans ?_ (hs.field.trans hs.edge)
    rw [← log_le_iff_le_exp (depth_pos c)]
    linarith only [u.center,hm]
  exact (hd _ (Chart.expense_one ho.price.1 u.size) c _ _ (hx.uniform t ht) ht₀ hx' _
    (Chart.field h s u hs hm he hh hi)).mono
      (expense ho.price.1 u.unit h.exponent u.size hw hu hk hc)

end UnitPrice

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
