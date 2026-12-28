module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Lie
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.PrimaryGram
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Spin.Sector

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace Insertion.Radial


/-! The angular action of the conformal magnetic kernel on the primary
space. The row form is the Gram norm of three translated components at
one common, strictly interior radius. -/

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ s t p d : ℝ} {i j : Fin 3}
    {x y : Space G Δ}

open StressTensor.Unitarity

def angles (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ) (d : ℝ) :
    Angular (Primary G Δ d) where
  X := J hc hb d (by decide : (0:Fin 3) ≠ 1)
  Y := J hc hb d (by decide : (0:Fin 3) ≠ 2)
  Z := J hc hb d (by decide : (1:Fin 3) ≠ 2)
  XY := J_XY hc hb
  YZ := J_YZ hc hb
  ZX := J_ZX hc hb
  skewX := J_skew hc hb _
  skewY := J_skew hc hb _
  skewZ := J_skew hc hb _

def turnX (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ) (d : ℝ) :
    Stress.Visible.Spin.Turn (angles hc hb d).X :=
  primaryTurn hc hb d (by decide : (0:Fin 3) ≠ 1)

def turnY (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ) (d : ℝ) :
    Stress.Visible.Spin.Turn (angles hc hb d).Y :=
  primaryTurn hc hb d (by decide : (0:Fin 3) ≠ 2)

def turnZ (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ) (d : ℝ) :
    Stress.Visible.Spin.Turn (angles hc hb d).Z :=
  primaryTurn hc hb d (by decide : (1:Fin 3) ≠ 2)

def turns (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ) (d : ℝ) :
    Stress.Visible.Spin.Turns (angles hc hb d) :=
  ⟨turnX hc hb d,turnY hc hb d,turnZ hc hb d⟩

def displacement (ht : UnitRadius t) (v : Angular.Row (Primary G Δ d)) : Space G Δ :=
  raised G Δ ht 0 v.1.val + raised G Δ ht 1 v.2.1.val + raised G Δ ht 2 v.2.2.val

theorem displacement_norm (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (ht : Regular t) (v : Angular.Row (Primary G Δ d)) :
    ‖displacement ht.radius v‖^2 =
      2 * (t^d)^2 * (d * Angular.pair v v + Angular.pair v ((angles hc hb d).L v)) := by
  rw [displacement,norm_add_sq_real,norm_add_sq_real,inner_add_left,
    primary_gram_diag hc hb ht,primary_gram_diag hc hb ht,primary_gram_diag hc hb ht,
    primary_gram_cross hc hb ht (by decide : (0:Fin 3) ≠ 1),
    primary_gram_cross hc hb ht (by decide : (0:Fin 3) ≠ 2),
    primary_gram_cross hc hb ht (by decide : (1:Fin 3) ≠ 2),
    Angular.pair_self,Angular.pair_L]
  unfold angles
  dsimp only
  ring

theorem angular_positive (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (d : ℝ) : (angles hc hb d).Positive d := by
  intro v
  obtain ⟨r,hr⟩ := exists_regular
  have hp := Real.rpow_pos_of_pos hr.radius.1 d
  have he := sq_nonneg ‖displacement hr.radius v‖
  rw [displacement_norm hc hb hr] at he
  exact nonneg_of_mul_nonneg_right he (by positivity)

end Insertion.Radial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
