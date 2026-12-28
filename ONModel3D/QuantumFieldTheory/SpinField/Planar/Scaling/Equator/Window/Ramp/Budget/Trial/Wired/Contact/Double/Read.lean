module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Contact.Definition

/-! The four-point and dipole continuations use the same prefix.
The dipole integrates to an actual visit. If its target is inside,
this visit has the full dipole weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Contact.Double

open NonGaussian.Bridge Thermal.Length.Arrival Thermal.Length.Weak
open scoped ENNReal

variable {V E α : Type} [Fintype V] [Fintype E] [DecidableEq V]
  (g : NonGaussian.Bridge.Graph V E) (H : Finset V) (T : Finset α) (f : α → V) (K ε : ℝ)

def read (v u : V) (q : V → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal K * ENNReal.ofReal (average g T f u v q) +
  ENNReal.ofReal ε * ENNReal.ofReal (response g q u v)

theorem read_comm (v u : V) (q : V → ℝ) : read g T f K ε v u q = read g T f K ε u v q := by
  have ha : average g T f u v q = average g T f v u q := by
    unfold average four
    rw [add_comm (Pi.single u 1)]
  rw [read,read,ha,response_comm]

theorem measurable (v u : V) : Measurable (read g T f K ε v u) :=
  (((average_continuous g T f u v).measurable.ennreal_ofReal).const_mul _).add
    (((continuous_response g u v).measurable.ennreal_ofReal).const_mul _)

theorem rejoin (hf : ∀ i ∈ T, f i ∈ H) (x v : V) {q : V → ℝ} (hq : 0 ≤ q) :
    enter g q x (· ∈ H) (read g T f K ε v) =
      ENNReal.ofReal K * ENNReal.ofReal (average g T f x v q) +
      ENNReal.ofReal ε * visit g q x v (· ∈ H) := by
  let F (i : V) (r : V → ℝ) := ENNReal.ofReal (average g T f i v r)
  let G (i : V) (r : V → ℝ) := ENNReal.ofReal (response g r i v)
  have hm (i) : Measurable (F i) :=
    (average_continuous g T f i v).measurable.ennreal_ofReal
  have hn (i) : Measurable (G i) :=
    (continuous_response g i v).measurable.ennreal_ofReal
  rw [visit_self g hq, ← average_rejoin g (A := (· ∈ H)) hq hf,
    ← enter_mul g _ hm, ← enter_mul g _ hn,
    ← enter_add g (fun i => (hm i).const_mul _) (fun i => (hn i).const_mul _)]
  rfl

theorem terminal (hf : ∀ i ∈ T, f i ∈ H) (x v : V) (hv : v ∈ H) {q : V → ℝ} (hq : 0 ≤ q) :
    enter g q x (· ∈ H) (read g T f K ε v) = read g T f K ε x v q := by
  rw [rejoin g H T f K ε hf x v hq, terminal_visit g hq x (show (· ∈ H) v from hv),
    read_comm g T f K ε x v]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Contact.Double
end
