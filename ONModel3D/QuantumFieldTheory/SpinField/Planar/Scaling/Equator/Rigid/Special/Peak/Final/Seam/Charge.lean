module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Seam.Scheme
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Obtain a uniform scalar price and the error from opening both comparison holes. -/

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

def growth (σ s : ℝ) := (1+σ)*exp (loss*s)

theorem growth_ge (hσ : 0 < σ) (hs : 0 ≤ s) : 1 ≤ growth σ s :=
  one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right hσ.le)
    (one_le_exp (mul_nonneg loss_pos.le hs))

def scaleFee (S : Scheme ν) (b σ s : ℝ) := S.data.full*growth σ s*b^(-(4:ℝ))
def changeFee (S : Scheme ν) (b σ s u : ℝ) :=
  S.data.fee*growth σ s*b^(-(5:ℝ))*u^(S.data.σ/2)

namespace Receiver

variable {S : Scheme F.ν}
variable (h : Receiver F w S a q M l s)
include h

theorem cost (hσ : 0 < σ) (hd : S.data.T.margin*b = d) (hs : 8*d ≤ 1)
    (ht : 34*b ≤ 1) (hb : w.u ≤ b) :
    let f := Single.field F w 0 σ 0
    let ω := Single.length 0 σ 0
    Paid (F.region 0 d) (F.site f) (actual F a w.u 0 ω f) (scaleFee S b σ s) ∧
      ∀ u ∈ Icc w.u b,
        Paid (F.region 0 d) (F.site f)
          (actual F a w.u 0 ω f - corrected F a u u 0 ω f) (changeFee S b σ s u) := by
  intro f ω
  have hg := growth_ge hσ h.scale
  let Y := inflate S.data _ hg
  have hv : 0 ≤ Y.H := Y.holder
  have hr : Source.Cloud.Regular f (F.position 0) Y.σ Y.H b := by
    have ha : Y.σ ≤ 2 := by linarith only [Y.exponent.2,Y.T.E.test.small]
    have hi := regular S.data.P.free S.gain S.codim hσ h.outer ha ht
    intro y hy
    have h₀ := zero_lt_one.trans_le S.gain.1
    have hl : σ ≤ growth σ s := (le_add_of_nonneg_left zero_le_one).trans
      (le_mul_of_one_le_right (by positivity) (one_le_exp (mul_nonneg loss_pos.le h.scale)))
    refine (hi _ hy).trans (mul_le_mul_of_nonneg_right ?_ (rpow_nonneg dist_nonneg _))
    change S.slope*S.B*σ ≤ S.data.H*growth σ s
    rw [S.field]
    exact mul_le_mul_of_nonneg_left hl (mul_nonneg S.positive.le h₀.le)
  have hc : |F.correction 1 0 ω / a| ≤ Y.D := by
    rw [Frame.correction_eq,Frame.position_zero,show ω 0 = 0 from zero_length σ]
    exact h.reference.trans (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (exp_pos _).le (le_add_of_nonneg_right hσ.le)) S.cap)
  have hp := Source.Expansion.comparison (P := Y.P) (T := Y.T) h.chain h.prepared hd hs
    Y.exponent h.slow Y.edge Y.pos (h.field hσ) hv hr hc ⟨h.limit,hb⟩
  have hk := increase S.data S.cost hg
  have h₁ := h.prepared.positive.trans_le h.limit
  have h₂ := h₁.trans_le hb
  refine ⟨hp.1.mono (mul_le_mul_of_nonneg_right hk.1 (by positivity)),fun u hu => ?_⟩
  have he := hp.2 u ⟨h.limit.trans hu.1,hu.2⟩
  rw [max_eq_right hu.1] at he
  exact he.mono (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk.2
    (by positivity)) (rpow_nonneg (h₁.le.trans hu.1) _))

end Receiver

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Seam
end
