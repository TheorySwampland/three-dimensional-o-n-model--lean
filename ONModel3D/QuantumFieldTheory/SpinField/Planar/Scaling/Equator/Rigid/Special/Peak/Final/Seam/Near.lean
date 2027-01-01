module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Bill
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Exterior
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Compare a short aperture to the scale of the moving mark while retaining its actual scalar amplitude. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam

open Critical NonGaussian Filter Real Set MeasureTheory Stress.Fixed
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame cut kernel)
open Selection.Speed (spacing)
open QFTInfra.Foundation (Point radius)
open QFTInfra.LatticeMaximalCorrelation (shift shift_smul)
open Source.Lattice (Window)
open Source.Insertion (cov drive bulk)
open scoped Topology

variable {F G : Frame} {X Y : Observable} {u v t s a b c d L R : ℝ} {w : Window}
    {x y : Point 2} {z : Site} {f g ω ψ : Point 2 → ℝ}

open WallFilter (m Polar Reading)
open Equator.Quiet.Profile.Insertion (Rate Pricing PositiveSource)
variable {M K H J α ε q l b₁ n : ℝ}

open Source (quadratic quadratic_nonneg)
open Source.Motion (D D_pos Q_nonneg)
open Source.Lattice (scalePrice)
open Equator.Quiet.Profile.Insertion (cut_mem cut_one)
variable {ν : Construction.Mesh.Grid.Law} {σ : ℝ}

open Price (Paid)
open Source.Representation
open Source.Expansion (Schedule actual corrected)
open Source.Cloud (Slice)
variable {C B δ γ : ℝ}

open QFTInfra.LatticeMaximalCorrelation (shift_zero)
open Source.Insertion (point_bounded)
open Source.Expansion (counter counter_le)
variable {S : Scheme F.ν}

open Equator.Quiet.Profile.Insertion

def shortPrice (S : Scheme ν) :=
  S.slope*S.B*(S.data.N*toll S*(Wall.pointFee S.data.P S.probe)*width^(-(4:ℝ)))

theorem Receiver.arrive (h : Receiver F w S a q M l s) (hσ : 0 < σ)
    (hb : w.u ≤ b) (hd : S.data.T.margin*b = d) (hu : 8*d ≤ 1) (ht : 34*b ≤ 1) :
    let f := Single.field F w 0 σ 0
    Paid (F.region 0 d) (F.site f) (F.insert w.u 0 f (Single.length 0 σ 0))
      (Seam.toll S*a*(1+σ)^(1/8:ℝ)*exp (loss*s)*d^(-(13/4:ℝ))) := by
  have hh := h.limit.trans hb
  have hc : 1 ≤ (1+σ)^(1/8:ℝ) :=
    one_le_rpow (le_add_of_nonneg_right hσ.le) (by norm_num)
  have h₂ : b ≤ 1 := by linarith only [ht]
  have hp := ((h.chain.chain S.data.T).slice le_rfl h₂).endpoint h.prepared hd hu
    S.data.exponent h.slow h.chain.sign h.chain.scale h.chain.small S.data.edge S.data.pos
    (h.field hσ) (mul_nonneg (modulus_nonneg S) (zero_le_one.trans hc))
    (h.regular hσ ht) (Single.length 0 σ 0) ⟨h.limit,hb⟩
  exact hp.1.mono (h.toll hh hd hu hc (zero_length σ))

theorem Receiver.close_sensor (h : Receiver F w S a q M l s) (hσ : 0 < σ)
    (hw : w.u ≤ opening S*‖x‖) (hx : ‖x‖ ∈ Ioc (0:ℝ) 1) :
    |k F w 0 σ x| ≤ shortPrice S*a*(1+σ)^(1/8:ℝ)*exp (loss*s)*‖x‖^(-(4:ℝ)) := by
  let d := width*‖x‖
  let b := opening S*‖x‖
  have h₁ : b ≤ d := mul_le_mul_of_nonneg_right (open_mem S).2 (norm_nonneg _)
  have h₂ : d ≤ width := mul_le_of_le_one_right (by unfold width; positivity) hx.2
  have h₃ : S.data.T.margin*b = d := by
    rw [show b = opening S*‖x‖ from rfl,← mul_assoc,opening,
      mul_div_cancel₀ _ (by linarith only [S.data.T.margin_ge] : S.data.T.margin ≠ 0)]
  have hu : 8*d ≤ 1 := by unfold width at h₂; linarith only [h₂]
  have ht : 34*b ≤ 1 := by unfold width at h₂; linarith only [h₂,h₁]
  have hl := (h.limit.trans hw).trans h₁
  have hf := h.field hσ
  have he := h.arrive hσ hw h₃ hu ht
  have hm := h.magnetic hf hl hu (-x)
  have hw' : 10^7*d ≤ ‖F.position (site F (-x))‖ := by
    have hi := (h.prepared.radius.trans h.prepared.room).trans hl
    have hj := norm_le_norm_sub_add (-x) (F.position (site F (-x)))
    rw [norm_neg] at hj
    unfold d width at hi ⊢
    linarith only [hi,hj,h.offset (-x),hx.1]
  have hp := (h.pair hf hl hw').cov he hm
  have hd := (drive_bound S.gain S.codim hσ w x).trans
    (mul_le_of_le_one_right (mul_nonneg S.positive.le S.data.field)
      (rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (Q_nonneg hσ.le _))
        (by norm_num)))
  have hz : cut w.u (-x) = 0 := cut_zero (h.prepared.positive.trans_le h.limit) (by
    have hv : w.u ≤ d := hw.trans h₁
    unfold d width at hv
    rw [norm_neg]
    linarith only [hv,hx.1])
  simp only [k,mul_zero,exp_zero,one_mul,neg_smul,one_smul,Single.kernel,Single.legMean,
    hz,zero_mul,sub_zero,abs_mul]
  refine (mul_le_mul hd hp (abs_nonneg _) ((abs_nonneg _).trans hd)).trans_eq ?_
  have hh : 0 < d := h.prepared.positive.trans_le hl
  have hh' : 0 < width := by unfold width; norm_num
  have hi : d^(-(13/4:ℝ))*d^(-(3/4:ℝ)) = width^(-(4:ℝ))*‖x‖^(-(4:ℝ)) := by
    rw [← rpow_add hh,show -(13/4:ℝ)+ -(3/4) = -4 by norm_num]
    exact mul_rpow hh'.le hx.1.le
  unfold pointCost shortPrice
  linear_combination S.slope*S.B*S.data.N*Seam.toll S*a*(1+σ)^(1/8:ℝ)*exp (loss*s)*
    Wall.pointFee S.data.P S.probe * hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam
end
