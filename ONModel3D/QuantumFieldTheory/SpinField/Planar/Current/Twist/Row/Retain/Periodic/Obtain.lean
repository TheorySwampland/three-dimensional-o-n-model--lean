module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Periodic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm.Shortage

/-! One chart size is valid for all dyadic indices and tolerances.
The lower threshold on the period can depend on both. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Periodic

open Filter StatisticalMechanics PhaseDiagram
open PhaseDiagram.Threshold (Side Cube)
open NonGaussian Bridge
open NonGaussian.Threshold (free_at_chi)
open Relative.Weak (State)
open Relative.Probe (frame frame_outside)
open Prediction (region region_mono)
open Region (place)

set_option maxHeartbeats 440000 in
theorem obtain_on :
    ∃ L : ℕ, 16 ≤ L ∧ ∀ M ≥ L, ∀ v : ℕ, ∀ {δ : ℝ}, 0 < δ → ∀ᶠ P : Side in atTop,
      ∀ (o : Cube P) (loc : Cube P → Site) (z : Site) (a : Cube P) (q : Cube P → ℝ),
      0 ≤ q → q ≤ 1 →
      (∀ i, loc i ∈ region z (M*2^v) → place o (loc i) = i) →
      (∀ x ∈ region z (M*2^v), q (place o x) = 1) →
      let S := panelAt o loc z a q
      S.Bounds law v ∧ Local.Legs law v S ∧
      Retain.Weak.Interior law (State.ofGraph S.graph S.q S.P) (frame S.o v) δ ∧
      Retain.Weak.Strong law (State.ofGraph S.graph 1 S.P) (frame S.o v) δ ∧
      Displace.Comparison S.graph S.q S.P Label.critical (frame S.o v) ∧
      S.Wide (Calm.shortageDemand law) v := by
  obtain ⟨L,hL,hi⟩ := interior
  obtain ⟨N,hn⟩ := panel
  refine ⟨max (L*16) N,by omega,?_⟩
  intro M hM v δ hd
  let s : ℕ := 16*2^v
  have hw : L*s ≤ M*2^v := by
    unfold s
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ ((le_max_left ..).trans hM)
  filter_upwards [hn M ((le_max_right ..).trans hM) v,
    hi L le_rfl s hd,strong s hd,four s (Calm.tolerance_pos free_at_chi v),
    Susceptibility.Kernel.tendsto_side.eventually (eventually_gt_atTop (2*s))]
      with P hp hI hs hF hP o loc z a q hq ht hl hf
  obtain ⟨hb,hg⟩ := hp o loc z a q hq ht hl hf
  have hh := hI o z q hq ht (fun x hx => hf x (region_mono z hw hx))
  have hr : frame z v ⊆ region z s := frame_outside z v
  refine ⟨hb,hg,hh.restrict hr,(hs o z 1 le_rfl).restrict hr,
    (comparison o z hP ht).restrict hr le_rfl,?_⟩
  intro x hx y hy u hu w hv
  exact hF o z x (hr hx) y (hr hy) u (hr hu) w (hr hv)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Periodic
