module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Asymmetric.Relax
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Shift.Physical
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Move to the lattice site nearest to the source center. The small
rounding displacement is accounted for in both distance estimates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Asymmetric

open Real Set Stress.Fixed Critical NonGaussian MeasureTheory
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Source.Lattice (Window)
open Source.Cloud (leg)
open Source.Insertion (cov)

variable {ν : Construction.Mesh.Grid.Law} {F : Frame} {G : Primitive.Control}
    {A B M a q p D l m e K C δ R u v σ d H : ℝ} {w : Window} {c : Point 2}
    {z : Site} {f g ω : Point 2 → ℝ}

open Source.Tail
open Equator.Quiet.Profile.Price (Paid)
variable {X Y Z : Observable} {t k s J L P : ℝ}
    {n i j : ℕ}

open Source.Tail.Outer (field hole index region blank_commute)
open Source.Tail.Center (extra signal)
variable {W : ℝ}

open Moment.Unit (frame pull)
open Source.Tail.Band (Allow)
variable {U T : ℝ}

variable {V : ℝ}

open Gap.Infinity (reduced reduced_bounded pairing_average mean_average shift_scalar)
variable {I O b r : ℝ} {g₀ : Point 2 → ℝ}

open Source.Lattice (siteAt)
open Source.Tail.Band (Guard fits)
open Equator.Quiet.Profile.Insertion (cut cut_one cut_zero cut_mem)
open QFTInfra.LatticeMaximalCorrelation (shift_zero)
variable {f₀ : Point 2 → ℝ} {α β δ₀ η θ : ℝ}

open Fee (masked)
open Source.Reference (scalar)
open Source.Tail.Remove (Watch Observer Charged)
variable {S : Shell F.ν B G} {ε δ' p' r₀ N Q : ℝ}

variable {h : Rule S}

namespace Context

variable (x : Context F h w M a q p D l ε A β C K)
include x

theorem moved (hf : PositiveSource f B) (hg : Decay S.σ A c f)
    (hz : ‖F.position z‖ ≤ 4*w.L) (hc : depth c ≤ w.L)
    (hH : 1 ≤ H) (hm : |F.correction 1 z ω| ≤ H*a) (hv : v ∈ Icc l w.u) :
    |F.one v z f ω| ≤ 4^5*K^6*A^(6*C)*a*H*(depth (F.position z-c))^(-4-8*ε) := by
  let j := siteAt F c
  let y := z-j
  have hj : ‖c-F.position j‖ ≤ 1 := by
    rw [← dist_eq_norm,dist_comm]
    exact (F.position_dist c).trans (exp_le_one_iff.mpr (neg_nonpos.mpr x.fixed.ready.time))
  have ht := norm_le_norm_sub_add (F.position j) c
  rw [norm_sub_rev] at ht
  have he : ‖F.position y‖ ≤ 6*w.L := by
    rw [show F.position y = F.position z-F.position j from F.position_sub z j]
    unfold depth at hc
    linarith only [norm_sub_le (F.position z) (F.position j),ht,hj,hz,hc,norm_nonneg c]
  have hl := norm_le_norm_sub_add (F.position z-c) (F.position j-c)
  rw [sub_sub_sub_cancel_right,← F.position_sub z j,norm_sub_rev (F.position j)] at hl
  have hu : depth (F.position z-c) ≤ ‖F.position y‖+2 := by
    unfold depth y
    linarith only [hl,hj]
  have hA := x.primitive.at_one G.rate.le x.depth
  have hb := Shift.one S.P.free x.fine.1 hA.1.bounded hf j y v ω
  have hw := Shift.correction F j y 1 ω
  rw [show y+j = z by unfold y; abel] at hb hw
  rw [hw] at hm
  rw [hb,← polynomial K x.limit.source C]
  have hV := x.limit.unit.trans x.beta
  have h₀ := x.slice.size
  have hs : 8*ε ∈ Ioc (0:ℝ) 1 := by
    constructor <;> linarith only [x.limit.excess.small.1,x.limit.excess.small.2]
  have h₁ : 1 ≤ depth (F.position z-c) := le_add_of_nonneg_right (norm_nonneg _)
  have hs' := Shift.decay hg F j
  have hf' := Kernel.Joint.source hf F j
  rcases le_total ‖F.position y‖ (2*(K*A^C)) with h₂|h₂
  · have hx := relax h₀ hH hV le_rfl h₁ (by linarith only [h₂,hu,hV]) hs
    rw [one_rpow,mul_one] at hx
    exact (x.local_one hf' hs' hH hm hv).trans hx
  have hd : K*A^C*depth (c-F.position j) ≤ ‖F.position y‖ := by
    rw [mul_comm,depth]
    exact (mul_le_mul_of_nonneg_right (by linarith only [hj] : 1+‖c-F.position j‖ ≤ 2)
      (zero_le_one.trans hV)).trans h₂
  have hr : 1 ≤ ‖F.position y‖ := by linarith only [hV,h₂]
  refine (x.far_one hf' hs' ⟨hd,he⟩ hH hm hv).trans (relax h₀ hH hV hr h₁ ?_ hs)
  linarith only [hu,hr,le_mul_of_one_le_left (zero_le_one.trans hr) hV]

end Context

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Asymmetric
end
