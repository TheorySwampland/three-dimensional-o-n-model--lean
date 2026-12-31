module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Tower

/-! A simultaneous infinite sweep. The switch at index m can
also impose the terminal low coordinate zero without changing
any row below m. Both choices use unscaled physical variables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration

open Filter
open scoped Topology

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {C b D γ r a : ℝ} {M : ℕ}

structure State (E U : Type*) where
  v : U
  low : ℕ → U
  high : ℕ → E

instance : Zero (State E U) := ⟨⟨0,fun _ => 0,fun _ => 0⟩⟩

namespace Data
variable (d : Data E U) (init : U → E) (step : ℕ → E → E)
    (x : State E U) (mask : ℕ → Bool)

def Valid (x : State E U) : Prop := ∀ j, d.Q j (x.high j) = 0

theorem valid_zero : d.Valid 0 := fun _ => map_zero _

def field (x : State E U) (j : ℕ) : E := d.S j (x.low j) + x.high j

theorem field_zero (j : ℕ) : d.field 0 j = 0 := by
  change d.S j 0 + 0 = 0
  rw [map_zero,add_zero]

def feed (x : State E U) : ℕ → E
  | 0 => init x.v - d.J x.v
  | j+1 => d.A j (x.high j) + (step j (d.field x j) - d.A j (d.field x j))

def adjust (x : State E U) (j : ℕ) := x.low j - d.Q j (d.feed init step x j)

def sweep (mask : ℕ → Bool) (x : State E U) : State E U where
  v := d.adjust init step x 0
  low j := if mask j then d.R j (d.adjust init step x (j+1)) else 0
  high j := d.lift j (d.adjust init step x j) + d.feed init step x j - d.S j (x.low j)

theorem valid_sweep : d.Valid (d.sweep init step mask x) := by
  intro j
  simp only [sweep,map_sub,map_add,d.read,d.project,adjust,sub_add_cancel,sub_self]

theorem fixed_field (h : d.sweep init step mask x = x) (j : ℕ) :
    d.field x j = d.lift j (d.adjust init step x j) + d.feed init step x j := by
  have hh := congrArg (fun y => y.high j) h
  change _ - d.S j (x.low j) = x.high j at hh
  rw [field,← hh,add_sub_cancel]

theorem initial (h : d.sweep init step mask x = x) : d.field x 0 = init x.v := by
  have hv : d.adjust init step x 0 = x.v := congrArg State.v h
  rw [d.fixed_field _ _ _ _ h,lift,hv,feed,add_sub_cancel]

theorem layer (h : d.sweep init step mask x = x) {j : ℕ} (hj : mask j = true) :
    d.field x (j+1) = step j (d.field x j) := by
  have hh := congrArg (fun y => y.low j) h
  simp only [sweep,hj,ite_eq_left] at hh
  rw [d.fixed_field _ _ _ _ h,lift,ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply,hh,feed,← add_assoc,← map_add,← field,add_sub_cancel]

theorem terminal (h : d.sweep init step mask x = x) {j : ℕ} (hj : mask j = false) :
    d.Q j (d.field x j) = 0 := by
  have hv : d.Valid x := h ▸ d.valid_sweep init step x mask
  have hh := congrArg (fun y => y.low j) h
  simp only [sweep,hj,Bool.false_eq_true,ite_eq_right,not_false_eq_true] at hh
  rw [field,map_add,d.project,hv j,add_zero,← hh]

end Data
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration
end
