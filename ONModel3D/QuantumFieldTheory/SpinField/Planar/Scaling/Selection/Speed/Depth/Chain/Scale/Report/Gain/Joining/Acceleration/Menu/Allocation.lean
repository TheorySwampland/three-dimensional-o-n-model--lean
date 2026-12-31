module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu.Reading
import Mathlib.Tactic.Ring

/-! Distribute a selected microscopic column over the parent
alphabet. This preserves the graph exactly after summing the
letters, even away from the reference parameter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu

open Filter
open scoped Topology

variable {U V E ι : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ι}


open Finset
open Recovery.Letter (Word)
variable {A : Type} [Fintype A] {m r : ℕ} (y : Reading A m r V E)

namespace Reading

variable (p : A → ℝ) (K : Word A m → A → ℝ) (F : Word A m → E)

def allocate (G : V →L[ℝ] E) (c : A) : V →L[ℝ] E :=
  p c • G + ∑ w, (K w c - p c) • (y.probe w).smulRight (F w)

theorem allocate_apply (G : V →L[ℝ] E) (c : A) (v : V) :
    y.allocate p K F G c v = p c • G v +
      ∑ w, (K w c - p c) • y.probe w v • F w := by
  rw [allocate,_root_.add_apply,_root_.sum_apply]
  rfl

theorem erased (hp : ∑ c, p c = 1) (hK : ∀ w, ∑ c, K w c = 1)
    (G : V →L[ℝ] E) (v : V) : ∑ c, y.allocate p K F G c v = G v := by
  simp only [allocate_apply,sum_add_distrib,← sum_smul,hp,one_smul]
  rw [sum_comm]
  simp only [← sum_smul,sum_sub_distrib,hK,hp,sub_self,zero_smul,sum_const_zero,add_zero]

theorem test (O : E →L[ℝ] ℝ) (v : V)
    (he : ∑ w, O (F w) * y.probe w v = O (y.graph v)) (c : A) :
    O (y.allocate p K F y.graph c v) = ∑ w, K w c * y.probe w v * O (F w) := by
  simp only [allocate_apply,map_add,map_smul,map_sum,smul_eq_mul,← he,mul_sum]
  rw [← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

end Reading
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu
end
