module

public import ONModel3D.StatisticalMechanics.Cylinder.Direction.Move
public import ONModel3D.StatisticalMechanics.Cylinder.Direction.Pole
public import ONModel3D.StatisticalMechanics.Cylinder.Character.Haar

/-! The action on the unit sphere and its right cosets. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Frame

open MeasureTheory Vacuum Direction PhaseDiagram
open Restriction (H)
open Character (haar)
open scoped InnerProductSpace ENNReal

variable {N L : ℕ+}

def act (g : GroupO N) : Spin N ≃ₜ Spin N := rotateSpin (orthogonal g)

theorem act_val (g : GroupO N) (x : Spin N) : (act g x).val = orthogonal g x.val := rfl

theorem act_one (x : Spin N) : act 1 x = x := by
  apply Subtype.ext
  exact PiLp.ext fun i => congrFun (Matrix.one_mulVec (fun j => x.val j)) i

theorem act_mul (g h : GroupO N) (x : Spin N) : act (g * h) x = act g (act h x) := by
  apply Subtype.ext
  exact PiLp.ext fun i => congrFun (Matrix.mulVec_mulVec (fun j => x.val j) g.val h.val).symm i

theorem act_preserving (g : GroupO N) :
    MeasurePreserving (act g) (sphereLaw N) (sphereLaw N) :=
  rotateSpin_measurePreserving _

theorem continuous_act (N : ℕ+) :
    Continuous fun p : GroupO N × Spin N => act p.1 p.2 := by
  have hc : Continuous fun p : GroupO N × Spin N =>
      p.1.val.mulVec (fun i => p.2.val i) := by
    refine continuous_pi fun i => ?_
    simp only [Matrix.mulVec, dotProduct]
    exact continuous_finsetSum _ fun j _ =>
      ((Degree.continuous_coordinate i j).comp continuous_fst).mul
        ((PiLp.continuous_apply 2 (fun _ : Fin N => ℝ) j).comp
          (continuous_subtypeVal.comp continuous_snd))
  exact ((PiLp.continuous_toLp 2 (fun _ : Fin N => ℝ)).comp hc).subtype_mk
    (fun p => (act p.1 p.2).property)

theorem column_mul (g h : GroupO N) : column (g*h) = act g (column h) :=
  act_mul g h (north N)

theorem act_north (g : GroupO N) : act g (north N) = column g := rfl

theorem act_stabilizer (h : H N) : act h.val (north N) = north N :=
  (stabilizer _).mp h.property

theorem same_column {g h : GroupO N} (he : column g = column h) :
    ∃ k : H N, h = g * k.val := by
  have hk : g⁻¹ * h ∈ H N := by
    rw [stabilizer, column_mul, ← he, ← column_mul, inv_mul_cancel, ← act_north, act_one]
  exact ⟨⟨_, hk⟩,(mul_inv_cancel_left g h).symm⟩

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Frame
end
