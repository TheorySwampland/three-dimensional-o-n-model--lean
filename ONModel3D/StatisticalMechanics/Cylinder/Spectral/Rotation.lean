module

public import ONModel3D.StatisticalMechanics.Cylinder.Spectral.Definition
public import ONModel3D.StatisticalMechanics.Cylinder.Degree.Group

/-! The common rotation is a continuous left action on layers. The
induced representation on waves uses pullback by the inverse. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Spectral

open MeasureTheory Filter FixedCenter
open Vacuum (law K B Space T lift)
open scoped InnerProductSpace ComplexConjugate Topology

variable {N L : ℕ+} {β b E : ℝ}

open Vacuum (turn)

theorem turn_mul (g h : GroupO N) (s : Layer N L) :
    turn L (g*h) s = turn L g (turn L h s) := by
  funext x
  apply Subtype.ext
  apply PiLp.ext
  intro i
  exact congrFun (Matrix.mulVec_mulVec (fun j => (s x).val j) g.val h.val).symm i

theorem turn_one (s : Layer N L) : turn L 1 s = s := by
  funext x
  apply Subtype.ext
  exact PiLp.ext fun i => congrFun (Matrix.one_mulVec (fun j => (s x).val j)) i

theorem continuous_turn (N L : ℕ+) :
    Continuous fun p : GroupO N × Layer N L => turn L p.1 p.2 := by
  apply continuous_pi
  intro x
  have hc : Continuous fun p : GroupO N × Layer N L =>
      p.1.val.mulVec (fun i => (p.2 x).val i) := by
    apply continuous_pi
    intro i
    simp only [Matrix.mulVec,dotProduct]
    exact continuous_finsetSum _ fun j _ => ((Degree.continuous_coordinate i j).comp
      continuous_fst).mul ((PiLp.continuous_apply 2 (fun _ : Fin N => ℝ) j).comp
        (continuous_subtypeVal.comp ((continuous_apply x).comp continuous_snd)))
  exact ((PiLp.continuous_toLp 2 (fun _ : Fin N => ℝ)).comp hc).subtype_mk
    (fun p => (turn L p.1 p.2 x).property)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Spectral
end
