module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Pair.Lattice

/-! Pair profiles are continuous away from the origin. The same limits hold for moving representatives, even when their common base point moves. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Pair

open Filter MeasureTheory QFTInfra.Foundation Threshold Qualification
open Spatial
open scoped Topology
variable {α : Type*} {f : Filter α} {v : α → ℕ}
  {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : Point 2}
  {x y : α → Site} {η t : ℝ} {r R : ℕ}

theorem distinct (hX : X ≠ 0) : Function.Injective ![X,(0 : Point 2)] := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [hX,Ne.symm hX]

theorem moving (h : Limit.Joint ν η f v) (b : Mode) (hX : X ≠ 0)
    (hx : Tendsto (fun a => point (v a) (x a)) f (𝓝 X)) :
    Tendsto (fun a => lattice ν b (x a) / reference ν b (2^(v a))) f
      (𝓝 (profile ν f v b X)) := by
  have he : Lift f v (fun a => ![x a,(0:Site)]) ![X,(0:Point 2)] := by
    intro i
    fin_cases i
    · exact hx
    have hz (v : ℕ) : point v 0 = 0 := by funext j; simp [point_apply]
    change Tendsto (fun a => point (v a) 0) f (𝓝 (0:Point 2))
    simp_rw [hz]
    exact tendsto_const_nhds
  have hu := h.moving (h := id) tendsto_id (labels b) (distinct hX) he
  simpa only [id_eq,kernel_eq h.free,sub_zero,profile] using hu

theorem subtract (h : Limit.Joint ν η f v) (b : Mode) (hxy : X ≠ Y)
    (hx : Tendsto (fun a => point (v a) (x a)) f (𝓝 X))
    (hy : Tendsto (fun a => point (v a) (y a)) f (𝓝 Y)) :
    Tendsto (fun a => lattice ν b (x a-y a) / reference ν b (2^(v a))) f
      (𝓝 (profile ν f v b (X-Y))) :=
  moving h b (sub_ne_zero.mpr hxy) (x := fun a => x a-y a) (by
    simp only [point_sub]
    exact hx.sub hy)

theorem continuous [f.NeBot] (h : Limit.Joint ν η f v) (b : Mode) :
    ContinuousOn (profile ν f v b) {x | x ≠ 0} := by
  have hc : Continuous (fun x : Point 2 => ![x,(0:Point 2)]) := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact continuous_id
    exact continuous_const
  exact (h.continuous (labels b) (W := {x | Function.Injective x}) fun _ h => h).comp
    hc.continuousOn (fun _ hx => distinct hx)

def axisPoint (t : ℝ) : Point 2 := Pi.single 0 t

theorem axis_ne (ht : 0 < t) : axisPoint t ≠ 0 := by
  intro h
  have hh := congrFun h 0
  simp [axisPoint,ht.ne'] at hh

theorem at_axis {m : α → ℕ}
    (hh : Tendsto (fun a => (m a:ℝ)/(2:ℝ)^(v a)) f (𝓝 t)) :
    Tendsto (fun a => point (v a) (Pi.single 0 (m a:ℤ))) f (𝓝 (axisPoint t)) := by
  refine tendsto_pi_nhds.mpr fun i => ?_
  by_cases hi : i = 0
  · simpa [hi,point_apply,axisPoint] using hh
  simp [point_apply,axisPoint,hi]
  exact tendsto_const_nhds

theorem unit_value [f.NeBot] (h : Limit.Joint ν η f v) (b : Mode) :
    profile ν f v b (axisPoint 1) = 1 := by
  have hh : Tendsto (fun a => (↑(2^(v a):ℕ):ℝ)/(2:ℝ)^(v a)) f (𝓝 1) := by
    simp
  refine tendsto_nhds_unique (moving h b (axis_ne zero_lt_one) (at_axis hh)) ?_
  exact tendsto_const_nhds.congr' (Eventually.of_forall fun a =>
    (div_self (ref_pos h.free b _).ne').symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Pair
end
