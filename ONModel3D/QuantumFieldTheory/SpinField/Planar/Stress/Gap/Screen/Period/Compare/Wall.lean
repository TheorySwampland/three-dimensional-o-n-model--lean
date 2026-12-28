module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Posterior.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Kernel

/-! # Wall replacement and the second moment of a separated pair -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Period.Compare

open Construction Construction.WallGate
open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open MeasureTheory Filter NonGaussian
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {r s N : ℕ} {C ε : ℝ}
    {X Y F : Observable} {x y : Site}

open Displacement.Report (wall)
open Displacement.Posterior (normMoment)

theorem local_of_continuous (hX : Continuous X)
    (hd : DependsOn X (box (s-1) : Set Site)) : Displacement.Posterior.Local s X :=
  ⟨.of_continuous hX,dependsOn_box_mono (Nat.sub_le s 1) hd⟩

theorem full_walls (hν : IsFreeBoundaryState betaChi ν) (hs : 0 < s)
    (hd : 16*(s:ℝ) < dist x y)
    (hX : Displacement.Posterior.Local s X) (hY : Displacement.Posterior.Local s Y) :
    (∫ σ, X (shift x σ) * Y (shift y σ) ∂ν.toMeasure) =
      ∫ σ, wall s X (shift x σ) * wall s Y (shift y σ) ∂ν.toMeasure := by
  have ha : Apart ![x,y] s := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [dist_comm y x]
  have hh : ∀ i : Fin 2, Displacement.Posterior.Local s (![X,Y] i) := by
    intro i
    fin_cases i
    · exact hX
    · exact hY
  have he := integral_boxWord_wall (X := ![X,Y]) hν hs ha (fun i => (hh i).bounded) (fun i => (hh i).depends)
  simpa only [boxWord,Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,wall] using! he

theorem reference_square {D : ℝ} (hc : Displacement.Posterior.Costs 2 C D)
    (hs : 2 ≤ s) (hr : 2*s ≤ r) (hx : x ∈ box r) (hy : y ∈ box r)
    (hd : 16*(s:ℝ) < dist x y) (hX : Displacement.Posterior.Local s X)
    (hY : Displacement.Posterior.Local s Y) :
    (∫ σ, (X (shift x σ) * Y (shift y σ))^2 ∂(freeCube r).toMeasure) ≤
      C^2 * (normMoment s 2 X * normMoment s 2 Y) := by
  have he := hc.two hs hr hx hy hd (hX.magnitude 2) (hY.magnitude 2)
  simpa only [normMoment,Displacement.Posterior.magnitude,QFTInfra.LatticeMaximalCorrelation.shift,
    Function.comp_apply,abs_pow,sq_abs,mul_pow] using! he

theorem wall_product_local (hs : 0 < s) (hsr : s ≤ r)
    (hx : x ∈ box r) (hy : y ∈ box r) (hX : Displacement.Posterior.Local s X)
    (hY : Displacement.Posterior.Local s Y) :
    DependsOn (fun σ => wall s X (shift x σ) * wall s Y (shift y σ)) (box (2*r) : Set Site) :=
  ((((hX.wall hs).translate hx).mul ((hY.wall hs).translate hy)).mono (by omega)).depends

theorem wall_product_continuous (x y : Site) (hX : Continuous X) (hY : Continuous Y)
    (hx : DependsOn X (box (s-1) : Set Site)) (hy : DependsOn Y (box (s-1) : Set Site)) :
    Continuous (fun σ => wall s X (shift x σ) * wall s Y (shift y σ)) :=
  ((continuous_gibbsAverage (.of_continuous hX) hx).comp (continuous_shift x)).mul
    ((continuous_gibbsAverage (.of_continuous hY) hy).comp (continuous_shift y))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Period.Compare
end
