module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Center.Prediction
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Choose a small guard and a much larger prediction wall for each
dyadic extension of a central source. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail

open Filter MeasureTheory Real Set Critical NonGaussian
open Stress.Fixed Stress.Fixed.Construction
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Equator.Quiet.Profile
open Insertion (Frame PositiveSource CompactSource)
open Price (Paid)

variable {F : Frame} {f : Point 2 → ℝ} {z : Site} {X Y : Observable}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {B M J L P k w R p C : ℝ}

namespace Center

def pin (F : Frame) := ⌈exp F.t/10^5⌉₊

def screen (F : Frame) (k : ℝ) := 4096*Count.inner (exp F.t) k

structure Window (F : Frame) (k : ℝ) : Prop where
  length : 10^6 ≤ exp F.t
  scale : 1 ≤ k
  smooth : F.ρ ∈ Ioc (0:ℝ) (1/10^10)

namespace Window

variable (e : Window F k)
include e

theorem large : 10^6 ≤ k*exp F.t :=
  e.length.trans (le_mul_of_one_le_left (exp_pos _).le e.scale)

theorem inner : 1 ≤ Count.inner (exp F.t) k ∧
    (Count.inner (exp F.t) k:ℝ) ≤ k/64*exp F.t ∧ k*exp F.t ≤ 128*(Count.inner (exp F.t) k:ℝ) :=
  Count.inner_bounds (by linarith only [e.large])

theorem positive : 2 ≤ screen F k := by unfold screen; have h := e.inner.1; omega

theorem screen_range :
    (screen F k : ℝ) ∈ Icc (32*k*exp F.t) (64*k*exp F.t) := by
  unfold screen
  push_cast
  constructor <;> linarith only [e.inner.2.1,e.inner.2.2]

theorem pin_bound : (pin F : ℝ) ≤ exp F.t/10^4 := by
  unfold pin
  linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ exp F.t/10^5),e.length]

theorem center : F.region 0 (1/10^9) ⊆ box (pin F) := by
  intro z hz
  rw [Frame.region,F.moved_iff,Frame.position_zero,dist_zero_right,Frame.position_norm,
    div_mul_cancel₀ _ (exp_pos _).ne'] at hz
  rw [mem_box_norm]
  exact hz.trans (Nat.cast_le.mpr (Nat.ceil_mono (by linarith only [e.length] :
    8*(1/10^9)*exp F.t ≤ exp F.t/10^5)))

theorem margin : 8192*pin F ≤ screen F k-1 := by
  have h : ((8192*pin F : ℕ) : ℝ) < (screen F k : ℝ) := by
    push_cast
    linarith only [e.pin_bound,e.screen_range.1,e.length,
      le_mul_of_one_le_left (exp_pos F.t).le e.scale]
  exact Nat.le_sub_one_of_lt (Nat.cast_lt.mp h)

theorem outside : Disjoint (F.bandSites k 0) (box (512*pin F)) := by
  refine Finset.disjoint_left.mpr fun z hz hm => ?_
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
  rw [zero_sub,mem_box_norm,norm_neg] at hm
  push_cast at hm
  linarith only [hm,e.pin_bound,(Count.mem_annulus.mp hy).2,e.inner.2.2,
    le_mul_of_one_le_left (exp_pos F.t).le e.scale,e.length]

theorem enclosed : F.bandSites k 0 ⊆ box (screen F k-1) := by
  intro z hz
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
  rw [zero_sub,mem_box_norm,norm_neg,← mem_box_norm]
  have h := e.inner.1
  apply Cut.box_subset _ (Count.mem_annulus.mp hy).1
  unfold screen
  omega

end Window

end Center

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail
end
