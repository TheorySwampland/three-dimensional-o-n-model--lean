module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Site
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The exchanged kernel outside the unit ball costs one physical amplitude, one local modulus and the source tail. -/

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

def width : ℝ := 1/10^9

def opening (S : Scheme ν) := width/S.data.T.margin

theorem open_mem (S : Scheme ν) : opening S ∈ Ioc (0:ℝ) width := by
  have hh := S.data.T.margin_ge
  have hm : 0 < S.data.T.margin := by linarith only [hh]
  have hw : 0 < width := by unfold width; positivity
  exact ⟨div_pos hw hm,div_le_self hw.le (by linarith only [hh])⟩

def outerCost (S : Scheme ν) :=
  S.slope*S.B * (S.data.N * (S.data.full * (opening S)^(-(4:ℝ))) * pointCost S width)

namespace Receiver

variable {S : Scheme F.ν}
variable (h : Receiver F w S a q M l s)
include h

theorem scalar (hσ : 0 < σ) (hw : w.u ≤ opening S) :
    let f := Single.field F w 0 σ 0
    Paid (F.region 0 width) (F.site f) (F.insert w.u 0 f (Single.length 0 σ 0))
      (a * scaleFee S (opening S) σ s) := by
  intro f
  have hd : S.data.T.margin * opening S = width :=
    mul_div_cancel₀ _ (by linarith only [S.data.T.margin_ge] : S.data.T.margin ≠ 0)
  have ht : 34*opening S ≤ 1 :=
    (mul_le_mul_of_nonneg_left (open_mem S).2 (by norm_num : (0:ℝ) ≤ 34)).trans
      (by unfold width; norm_num)
  have hp := ((h.cost hσ hd (by unfold width; norm_num) ht hw).1.smul a)
  rw [Source.Expansion.actual,Source.Cloud.leg,smul_inv_smul₀ h.chain.size.ne',
    abs_of_pos h.chain.size] at hp
  exact hp

theorem exterior (hσ : 0 < σ) (hw : w.u ≤ opening S) (hρ : F.ρ ≤ 1/2)
    (hx : 1 ≤ ‖x‖) :
    |k F w 0 σ x| ≤ outerCost S*a*growth σ s*
      (1+σ*Source.quadratic x)^(-(9/4:ℝ)) := by
  have ht := hw.trans (open_mem S).2
  have hu := h.limit.trans ht
  have hx' : 1 ≤ ‖-x‖ := by rwa [norm_neg]
  have hf := h.field hσ
  have hp := (h.pair hf hu (h.separated hρ hx')).cov (h.scalar hσ hw)
    (h.magnetic hf hu (by unfold width; norm_num) (-x))
  have hd := drive_bound S.gain S.codim hσ w x
  have hb := (abs_nonneg _).trans hd
  have he : cut w.u (-x) = 0 := Equator.Quiet.Profile.Insertion.cut_zero
    (h.prepared.positive.trans_le h.limit) (by unfold width at ht; linarith only [ht,hx'])
  simp only [k,mul_zero,exp_zero,one_mul,neg_smul,one_smul,Single.kernel,Single.legMean,
    he,zero_mul,sub_zero,abs_mul]
  exact (mul_le_mul hd hp (abs_nonneg _) hb).trans_eq (by unfold scaleFee outerCost; ring)

end Receiver

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam
end
