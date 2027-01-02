module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Registration.Model
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Embed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Clearance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Arm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Attach a plain magnetic leg at each original physical point. The pole
is the point itself and the charge is rounded down in period units. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard

open Network Network.Flow
open Atlas (Cell embed embed_norm origin)
open QFTInfra.Foundation (Point Config radius)
open Spherical.Projection.Registration (Model)
open Mixed (Graph)
open Critical (Spacing)
open Network.Volume (unitVolume unitVolume_pos)
open scoped Classical

variable {κ : Type} {F : Frame κ} {n : ℕ} {r : ℝ}
    (M : Model F) (c : Fin n → Fin 2) (x : Config 2 n) (a : Fin n → Spacing)

def legs : Graph where
  word := ⟨n,fun i => .inl (0,a i,c i)⟩
  pole := embed ∘ x
  unit i := embed_norm (x i)

theorem position (i : Fin n) : (legs c x a).point i = embed (x i) :=
  Atlas.chart_zero (embed_norm _)

theorem center (i : Fin n) : QFTInfra.Foundation.radius ((legs c x a).word.2 i).center = 0 := by
  change QFTInfra.Foundation.radius (0 : Point 2) = 0
  simp [QFTInfra.Foundation.radius]

theorem unit_zero : Atlas.unit 0 = 1 := by
  norm_num [Atlas.unit,QFTInfra.Foundation.radius]

theorem initial (i : Fin n) : (legs c x a).initialScale i = (a i).val := by
  change Atlas.unit 0 * (a i).val = _
  rw [unit_zero,one_mul]

theorem final (B : ℝ) (i : Fin n) : (legs c x a).finalScale B i = (a i).val :=
  initial c x a i

theorem plain : Plain (legs c x a).word := fun _ => rfl

theorem unmarked : count (legs c x a).word.2 = 0 :=
  Finset.sum_eq_zero fun i _ => plain c x a i

def tick (r : ℝ) : Spacing :=
  ⟨F.period^F.octave (r/(4*M.guard)),zpow_pos F.period_pos _⟩

theorem tick_power (r : ℝ) :
    F.period^F.octave (tick M r).val = (tick M r).val :=
  Slot.tuned_of_power F (p := F.octave (r/(4*M.guard))) rfl

theorem tick_upper (hr : 0 < r) : M.guard*(tick M r).val ≤ r/4 := by
  have hg := zero_lt_one.trans_le M.guard_pos
  have h := (Room.octave_bounds F (div_pos hr (by positivity : 0 < 4*M.guard))).1
  change (tick M r).val ≤ _ at h
  linarith only [(le_div_iff₀ (by positivity : 0 < 4*M.guard)).mp h]

theorem tick_le (hr : 0 < r) : (tick M r).val ≤ r := by
  have hh := le_mul_of_one_le_left (tick M r).property.le M.guard_pos
  linarith only [hh,tick_upper M hr,hr]

def factor : ℝ := 4*M.guard*F.period

theorem factor_pos : 0 < factor M :=
  mul_pos (mul_pos (by norm_num) (zero_lt_one.trans_le M.guard_pos)) F.period_pos

theorem factor_bound (hr : 0 < r) : r ≤ factor M * (tick M r).val := by
  have hg := zero_lt_one.trans_le M.guard_pos
  have h := (Room.octave_bounds F (div_pos hr (by positivity : 0 < 4*M.guard))).2
  change _ < (tick M r).val * F.period at h
  unfold factor
  linarith only [(div_lt_iff₀ (by positivity : 0 < 4*M.guard)).mp h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard
end
