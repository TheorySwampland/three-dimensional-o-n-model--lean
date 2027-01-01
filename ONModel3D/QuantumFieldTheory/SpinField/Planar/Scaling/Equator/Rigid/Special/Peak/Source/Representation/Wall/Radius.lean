module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Representation.Wall.Magnetic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Representation.Wall.Pack
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Representation.Wall.Outer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Pair.Shell.Restore
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Expansion.Line
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The two prediction regions use fixed ratios to the observed distance. The outer reading stays on a fixed macroscopic wall. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Representation.Wall

open MeasureTheory Real Set Stress.Fixed NonGaussian
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift shift_zero)
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion
open Equator.Quiet.Profile.Price (Paid)
open Equator.Window.Ramp.Budget.Plan.Scale (leg)
open Selection.Observation.Estimate.Single (spin)

open Expansion (Schedule)
open Equator.Quiet.Profile.Insertion.Frame (RadiusBound)
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {B : ℝ}

def δ : ℝ := 1/10000000
def μ (T : Rate ν) := δ/T.margin
def width : ℝ := 1/8

theorem δ_mem : δ ∈ Ioc (0:ℝ) 1 := by unfold δ; constructor <;> norm_num
theorem width_pos : 0 < width := by unfold width; norm_num
theorem width_small : 8*width ≤ 1 := by unfold width; norm_num

theorem μ_mem (T : Rate ν) : μ T ∈ Ioc (0:ℝ) δ :=
  ⟨div_pos δ_mem.1 (by linarith only [T.margin_ge]),
    div_le_self δ_mem.1.le (by linarith only [T.margin_ge])⟩

theorem μ_top (T : Rate ν) : μ T ∈ Ioc (0:ℝ) 1 :=
  ⟨(μ_mem T).1,(μ_mem T).2.trans δ_mem.2⟩

theorem ratio (T : Rate ν) (r : ℝ) : T.margin*(μ T*r) = δ*r := by
  rw [μ,← mul_assoc,mul_div_cancel₀ _ (by linarith only [T.margin_ge] : T.margin ≠ 0)]

structure Room (F : Frame) {B : ℝ} (S : Schedule F.ν B) (n : ℕ) (l r : ℝ) : Prop where
  pos : 0 < r
  upper : S.T.margin*r ≤ width
  aperture : l ≤ μ S.T*r
  resolve : 128 ≤ μ S.T*r*exp F.t
  threshold : n ≤ ⌈8*(δ*r)*exp F.t⌉₊
  cubic : F.ρ ≤ (μ S.T*r)^3

namespace Room

variable {F : Frame} {S : Schedule F.ν B} {n : ℕ} {l r : ℝ} (h : Room F S n l r)

include h

theorem lower : 0 < μ S.T*r := mul_pos (μ_mem _).1 h.pos

theorem le : μ S.T*r ≤ δ*r := mul_le_mul_of_nonneg_right (μ_mem _).2 h.pos.le

theorem within : δ*r ≤ r := mul_le_of_le_one_left h.pos.le δ_mem.2

theorem order : r ≤ S.T.margin*r := by linarith only [h.pos,S.T.margin_mul h.pos.le]

theorem mem : r ∈ Ioc (0:ℝ) 1 := ⟨h.pos,by linarith only [h.order,h.upper,width_small]⟩

theorem large : 128 ≤ r*exp F.t :=
  h.resolve.trans (mul_le_mul_of_nonneg_right (h.le.trans h.within) (exp_pos _).le)

theorem thin : 8*(μ S.T*r) ≤ 1 := by
  linarith only [h.le,h.within,h.order,h.upper,width_small]

end Room

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Representation.Wall
end
