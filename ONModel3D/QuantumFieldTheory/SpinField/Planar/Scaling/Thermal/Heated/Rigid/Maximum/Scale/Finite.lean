module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Maximum.Row.Sequence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Maximum.Upper.Level

/-! A visible pair is incompatible with vanishing on any bounded interval of observation widths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Maximum.Run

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
open Rigid.Local.Flip (act zero zero_act)
variable {ν : Collision.State} {L : ℕ}

variable (s : Run ν)

def Visible : Prop :=
  ∃ δ > (0:ℝ), ∃ c > (0:ℝ), ∃ x y : ℕ → Site, ∀ᶠ i in atTop,
    x i ∈ box (12*s.R i) ∧ y i ∈ box (12*s.R i) ∧ δ * s.R i ≤ ‖x i-y i‖ ∧
      c * level (s.seq.β i) (12*s.R i)^2 ≤ s.seq.l i (cosine (dipole (x i) (y i)))

theorem finite (hv : Local.Result ν) (hs : s.Visible) (hk : 1 ≤ k)
    (hr : ∀ i, s.R i ≤ k*s.n i) : False := by
  obtain ⟨δ,hδ,c,hc,x,y,hxy⟩ := hs
  have hlim := hv s.seq s.bounds s.turn (12*k) (by omega) δ hδ x y (by
    filter_upwards [hxy] with i hi
    have h : 12*s.R i ≤ 12*k*s.n i := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ (hr i)
    exact ⟨Cut.box_subset h hi.1,Cut.box_subset h hi.2.1,
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (s.d i).peak.low) hδ.le).trans hi.2.2.1⟩)
  have hk' : 0 < ((12*k:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  have hu : 0 < c / ((12*k:ℕ):ℝ)^3 := by positivity
  obtain ⟨i,hi,ht⟩ := (hxy.and (hlim.eventually_lt_const hu)).exists
  have hb := Length.in_band (s.d i).peak.row.band
  have hn := (s.d i).pos
  have hR : s.n i ≤ s.R i := (s.d i).peak.low
  have hp : 0 < level (s.seq.β i) (s.seq.n i)^2 := sq_pos_of_pos (level_pos hb hn)
  have hw : 12*s.R i ≤ 12*k*s.n i := by
    rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (hr i)
  have he : level (s.seq.β i) (s.seq.n i)^2 ≤
      ((12*k:ℕ):ℝ)^3 * level (s.seq.β i) (12*s.R i)^2 :=
    level_compare hb hn (hR.trans (Nat.le_mul_of_pos_left _ (by decide))) hw
  rw [div_lt_div_iff₀ hp (by positivity)] at ht
  exact ht.not_ge ((mul_le_mul_of_nonneg_left he hc.le).trans
    ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right hi.2.2.2 (by positivity))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Maximum.Run
end
