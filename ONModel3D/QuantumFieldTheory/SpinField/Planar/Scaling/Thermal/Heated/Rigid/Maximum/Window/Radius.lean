module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Maximum.Lower.Location
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Maximum.Upper.State
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local.Turn

/-! A common integer cutoff keeps every displaced outer pair uniformly far from the observation box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Maximum

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress
open Stress.Fixed (Observable IsBoundedObservable)
open Detect (Row)
open NonGaussian (betaChi)
open NonGaussian.Bridge.Arm (readCharge)
open Length.Weak (level level_pos level_sq)
open Heat (cosine)
open Truncate (Strong high high_nonneg)
open Truncate.IR (response shiftedRead)
open scoped Topology

variable {β C B N D δ ε : ℝ} {μ : Collision.State} {a b x y z : Site}
    {R r T n J k : ℕ} {l : Observable → ℝ}

open Rigid.Local (Flip)
open Rigid.Local.Flip (act act_sub act_join act_box norm_act zero zero_act)

variable {s : ℝ}

def width (s : ℝ) := ⌊s / 16⌋₊

theorem width_top : Tendsto width atTop atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_id.atTop_div_const (by norm_num : (0:ℝ) < 16))

theorem width_bounds (hs : 32 ≤ s) : 16*(width s:ℝ) ≤ s ∧ s ≤ 32*(width s:ℝ) := by
  have hl := Nat.floor_le (by linarith only [hs] : 0 ≤ s/16)
  have hu := Nat.lt_floor_add_one (s/16)
  unfold width
  constructor <;> linarith only [hs,hl,hu]

theorem box_bounds (hs : 32 ≤ s) (n : ℕ) :
    16 * ((width s*n:ℕ):ℝ) ≤ s*n ∧ s*n ≤ 32 * ((width s*n:ℕ):ℝ) := by
  obtain ⟨hl,hu⟩ := width_bounds hs
  rw [Nat.cast_mul,← mul_assoc,← mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg _),
    mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg _)⟩

theorem Shell.flip (h : Shell s n a b) (g : Flip) : Shell s n (act g a) (act g b) := by
  exact ⟨by rw [norm_act]; exact h.left,by rw [norm_act]; exact h.right,
    by rw [← act_sub,norm_act]; exact h.gap⟩

theorem shifted_norm (hs : 32 ≤ s) (hx : ‖x‖ ∈ Set.Icc (10*s*n) (20*s*n))
    (hz : z ∈ box (width s*n)) :
    ‖x-z‖ ∈ Set.Icc (9*s*n) (21*s*n) := by
  have hl := (box_bounds hs n).1
  have hu := mem_box_norm.mp hz
  have hn := norm_nonneg z
  exact ⟨by linarith only [hl,hu,hn,hx.1,norm_le_norm_sub_add x z],
    by linarith only [hl,hu,hn,hx.2,norm_sub_le x z]⟩

theorem Shell.distant (h : Shell s n a b) (hs : 32 ≤ s) : Distant (width s*n) a b := by
  intro z hz
  obtain ⟨hl,hu⟩ := box_bounds hs n
  have h₀ : 0 ≤ s*n := mul_nonneg (by linarith only [hs]) (Nat.cast_nonneg _)
  have ha := shifted_norm hs h.left hz
  have hb := shifted_norm hs h.right hz
  have he (x : Site) (hx : ‖x‖ ≤ 21*s*n) : x ∈ box (1024*(width s*n)) := by
    rw [mem_box_norm,Nat.cast_mul,Nat.cast_ofNat]
    linarith only [hx,hu,h₀]
  refine ⟨he _ ha.2,he _ hb.2,by linarith only [ha.1,hl,h₀],
    by linarith only [hb.1,hl,h₀],?_⟩
  rw [sub_sub_sub_cancel_right]
  linarith only [h.gap,hl,h₀]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Maximum
end
