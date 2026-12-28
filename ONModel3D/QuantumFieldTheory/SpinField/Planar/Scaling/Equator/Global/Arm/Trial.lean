module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Trial

/-! Recover the touching contact from positive-distance measurements.
The two zero-length choices pick out the conditioning half disks,
so all four terms use the same type of test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Window.Pulse


variable {X : Type*} [TopologicalSpace X] {Y : ℝ → X} {K : Set X}
    {S : Finset Sweep.Site → ℝ} {v w l e : ℝ}

def Exterior (Y : ℝ → X) (K : Set X) (S : Finset Sweep.Site → ℝ) : Prop :=
  ∀ v w l e, 0 ≤ v → 0 ≤ w → 0 < e → e < l →
    Determined Y K (fun t => mutualCost S (Slot.A (exp t) v l e) (Slot.B (exp t) w l e))

def Fine (S : Finset Sweep.Site → ℝ) : Prop :=
  ∀ v w, 0 < v → 0 < w → ∀ ε > (0:ℝ), ∃ l e : ℝ, 0 < e ∧ e < l ∧
    ∀ᶠ r in atTop, |contact S r (v*r) (w*r) - Slot.trial S r v w l e| ≤ ε

theorem left_zero (r l e : ℝ) : Slot.A r 0 l e = Slot.K r e := by
  simp [Slot.A,Slot.left,Slot.front,Slot.D]

theorem right_zero (r l e : ℝ) : Slot.B r 0 l e = Slot.L r e := by
  simp [Slot.B,Slot.right,Slot.back,Slot.D]

theorem Exterior.trial (h : Exterior Y K S) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (he : 0 < e) (hl : e < l) :
    Determined Y K (fun t => Slot.trial S (exp t) v w l e) := by
  obtain ⟨a,ha⟩ := h v w l e hv hw he hl
  obtain ⟨b,hb⟩ := h 0 w l e le_rfl hw he hl
  obtain ⟨c,hc⟩ := h v 0 l e hv le_rfl he hl
  obtain ⟨d,hd⟩ := h 0 0 l e le_rfl le_rfl he hl
  refine ⟨fun P => a P - b P - c P + d P,fun P hP t ht hy => ?_⟩
  have h₁ := (ha P hP t ht hy).sub (hb P hP t ht hy)
  have h₂ := (h₁.sub (hc P hP t ht hy)).add (hd P hP t ht hy)
  simpa only [Function.comp_def,Slot.trial_eq,left_zero,right_zero] using h₂

theorem Exterior.joint (h : Exterior Y K S) (hy : Trajectory Y K) (hf : Fine S)
    (v w : ℝ) (hv : 0 < v) (hw : 0 < w) : Determined Y K (joint S v w) := by
  apply of_approximation hy
  intro ε hε
  obtain ⟨l,e,he,hl,ha⟩ := hf v w hv hw ε hε
  refine ⟨_,h.trial hv.le hw.le he hl,?_⟩
  filter_upwards [tendsto_exp_atTop.eventually ha] with t ht
  rw [Arm.joint,mul_comm (exp t) v,mul_comm (exp t) w]
  exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm
end
