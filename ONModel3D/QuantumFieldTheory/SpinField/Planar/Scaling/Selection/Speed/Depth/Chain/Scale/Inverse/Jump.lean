module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Adjacent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Restriction

/-! The first coefficient of the projected reading gives the
adjacent displacement up to a quadratic error. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Inverse

open Filter Asymptotics
open scoped Topology

variable {X V U : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup U] [NormedSpace ℝ U]
    {l : Filter ℕ} {a : ℕ → ℝ} {d : ℕ → X} {p : Path.Series.Family ℕ X V}

theorem jump (h : Path.Move.Adjacent l a d p) (hp : Meet.BoundedCoeff l p)
    (ha : Tendsto a l (𝓝 0)) (hd : d =O[l] a) (L : V →L[ℝ] U) :
    (fun n => L (Path.origin (p (n+1)) - Path.origin (p n)) -
      Path.origin (Path.Secant.derivative (Path.Move.read L p) n) (d n))
      =O[l] fun n => a n ^ 2 := by
  obtain ⟨m,hm,he⟩ := ((eventually_ge_atTop 1).and (h 2)).exists
  have ht := Path.Move.lower (k := 1) (N := 2) hp hd ha hm (by decide)
  have hh : (fun n => Path.origin (p (n+1)) - Meet.jet p 1 d n) =O[l] fun n => a n ^ 2 :=
    (ht.sub he).congr_left fun n => sub_sub_sub_cancel_left _ _ _
  have hj (n : ℕ) :
      L (Meet.jet p 1 d n) = L (Path.origin (p n)) +
        Path.origin (Path.Secant.derivative (Path.Move.read L p) n) (d n) := by
    have hz : p n 0 (fun _ => d n) = Path.origin (p n) := congrArg (p n 0) (Subsingleton.elim _ _)
    simp only [Meet.jet,FormalMultilinearSeries.partialSum,Finset.sum_range_succ,
      Finset.sum_range_zero,zero_add,hz,map_add,
      Path.Secant.derivative,Path.Series.origin_deriv,Path.Move.read,
      ContinuousLinearMap.compFormalMultilinearSeries_apply']
  refine ((L.isBigO_comp _ l).trans hh).congr_left fun n => ?_
  simp only [map_sub,hj,sub_add_eq_sub_sub]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Inverse
end
