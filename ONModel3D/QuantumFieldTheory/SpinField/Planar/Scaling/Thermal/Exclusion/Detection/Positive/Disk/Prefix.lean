module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Commute
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Clamp

/-! A single vacuum tolerance suffices for any finite table of trial
vectors and both outputs obtained from exterior preparations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped Classical InnerProductSpace Topology
open Wall (Observable vacuum)
open Transfer (plane)
open Rank (Patch element coord bottom)
open FixedCenter.Large.Projection (lift inner_lift)

variable {h : ℕ}

namespace Split

open Cross.Plane (State)
open ContinuousLinearMap (adjoint)

theorem norm_actual (hh : 1 ≤ h) {S : Mask h} (Y : Operator S) : ‖actual hh Y‖ ≤ 1 := by
  rw [actual,← pull]
  exact (enlarge Y).norm_pull _

def Accepts (hh : 1 ≤ h) {S : Mask h} (Y : Operator S) (x : State) (δ ε : ℝ) : Prop :=
  Responds hh x δ ε ∧ Responds hh (actual hh Y x) δ ε ∧
    Responds hh (adjoint (actual hh Y) x) δ ε

theorem Accepts.mono {hh : 1 ≤ h} {S : Mask h} {Y : Operator S} {x : State} {δ η ε : ℝ}
    (ha : Accepts hh Y x δ ε) (he : η ≤ δ) : Accepts hh Y x η ε :=
  ⟨ha.1.mono he,ha.2.1.mono he,ha.2.2.mono he⟩

theorem Accepts.close {hh : 1 ≤ h} {S : Mask h} {Y : Operator S} {x : State} {δ ε : ℝ}
    (ha : Accepts hh Y x δ ε) {J : Type} [Fintype J] {c : Cells S J}
    (hp : dist (actual hh c.projection origin) origin ≤ δ) :
    Close hh c Y x ε := by
  let T := inside c.projection
  have ht : ‖T‖ ≤ 1 := by
    rw [← (extension hh).norm_act]
    exact norm_actual hh c.projection
  exact ⟨ha.1 T ht hp,ha.2.1 T ht hp,ha.2.2 T ht hp⟩

variable {ι : Type*} {l : Filter ι} {d : ι → ℕ} {S : ∀ i, Mask (d i)}
  {hd : ∀ i, 1 ≤ d i} {Y : ∀ i, Operator (S i)} {v : ℕ → ι → State}

def Reachable (l : Filter ι) (hd : ∀ i, 1 ≤ d i) (Y : ∀ i, Operator (S i))
    (v : ℕ → ι → State) : Prop :=
  ∀ k, Remote l hd (v k) ∧ Remote l hd (fun i => actual (hd i) (Y i) (v k i)) ∧
    Remote l hd (fun i => adjoint (actual (hd i) (Y i)) (v k i))

theorem Reachable.one (hr : Reachable l hd Y v) (k : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ᶠ i in l, Accepts (hd i) (Y i) (v k i) δ ε := by
  obtain ⟨h₁,h₂,h₃⟩ := hr k
  obtain ⟨a,ha,ha'⟩ := h₁.responds he
  obtain ⟨b,hb,hb'⟩ := h₂.responds he
  obtain ⟨c,hc,hc'⟩ := h₃.responds he
  refine ⟨min a (min b c),lt_min ha (lt_min hb hc),?_⟩
  filter_upwards [ha',hb',hc'] with i hi hj hk
  exact ⟨hi.mono (min_le_left ..),hj.mono (min_le_of_right_le (min_le_left ..)),
    hk.mono (min_le_of_right_le (min_le_right ..))⟩

theorem Reachable.prefix (hr : Reachable l hd Y v) (n : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ k < n, ∀ᶠ i in l, Accepts (hd i) (Y i) (v k i) δ ε := by
  induction n with
  | zero => exact ⟨1,zero_lt_one,fun k hk => by omega⟩
  | succ n ih =>
    obtain ⟨a,ha,ha'⟩ := ih
    obtain ⟨b,hb,hb'⟩ := hr.one n he
    refine ⟨min a b,lt_min ha hb,fun k hk => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h | rfl
    · exact (ha' k h).mono fun _ hi => hi.mono (min_le_left ..)
    exact hb'.mono fun _ hi => hi.mono (min_le_right ..)

end Split

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
