module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Twist.Main
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Posterior.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Wall

/-! # A common reference law for local charts and the full lattice -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Period.Compare

open Construction Construction.WallGate
open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open MeasureTheory Filter NonGaussian
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {r s N : ℕ} {C ε : ℝ}
    {X Y F : Observable} {x y : Site}

/-- A distant cut has a multiplicative cost arbitrarily close to one. -/
theorem small_cost (ht : Current.BoundedTwist) (hε : 0 < ε) :
    ∃ (M : ℕ) (C : ℝ), 1 ≤ M ∧ 1 < C ∧ 4 * (C-1) * C ≤ ε^2 ∧
      ∀ (r s : ℕ), 1 ≤ r → M*r ≤ s →
        Cost betaChi (box (4*s)) (box r) (cubeWall (4*s)) C := by
  let g := fun η : ℝ => 4 * (Real.exp (2*η)-1) * Real.exp (2*η)
  have hg : Continuous g := by unfold g; fun_prop
  have he : g 0 < ε^2 := by
    simpa only [g,mul_zero,Real.exp_zero,sub_self,zero_mul] using sq_pos_of_pos hε
  have hh : ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < η := self_mem_nhdsWithin
  obtain ⟨η,hη,hb⟩ := (hh.and
    (((hg.tendsto 0).eventually_lt_const he).filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨M,hM,hu⟩ := Thin.smallCross ht η hη
  refine ⟨M,Real.exp (2*η),hM,Real.one_lt_exp_iff.mpr (by positivity),hb.le,?_⟩
  intro r s hr hs
  have hrs : r ≤ s := (Nat.le_mul_of_pos_left r hM).trans hs
  have hd : Disjoint (box r) (cubeWall (4*s)) :=
    (cube_disjoint (show 0 < s by omega)).mono_left (Critical.Cut.box_subset hrs)
  have hc := hu r (4*s) hr (by omega) 0 (box (4*s)) (box r) (cubeWall (4*s))
    (fun x hx => by rw [sub_zero]; exact Critical.mem_box_norm.mp hx)
    (fun x hx => by rw [sub_zero,Thin.wall_norm hx])
  have hq : (r:ℝ) / ((4*s:ℕ):ℝ) ≤ 1 :=
    (div_le_one (Nat.cast_pos.mpr (by omega : 0 < 4*s))).mpr
      (Nat.cast_le.mpr (by omega))
  have hx : Angle.UniformCross (box (4*s)) (box r) (cubeWall (4*s)) η :=
    fun t hp => (hc t hp).trans (mul_le_of_le_one_right hη.le
      ((Real.sqrt_le_sqrt hq).trans_eq Real.sqrt_one))
  exact hx.cost hd

/-- The full free state satisfies the same cut domination as finite charts. -/
theorem full_upper (hν : IsFreeBoundaryState betaChi ν) (hr : r ≤ s) (hs : 0 < s)
    (hc : Cost betaChi (box (4*s)) (box r) (cubeWall (4*s)) C) (hC : 0 < C)
    (hf : Continuous F) (hl : DependsOn F (box r : Set Site)) (hn : ∀ σ, 0 ≤ F σ) :
    (∫ σ, F σ ∂ν.toMeasure) ≤ C * ∫ σ, F σ ∂(freeCube s).toMeasure := by
  have ht := (isFreeBoundaryState_iff_tendsto _ _ (fun _ => exterior 0)).mp hν
  let f : ContinuousMap (SpinConfiguration 2) ℝ := ⟨F,hf⟩
  refine le_of_tendsto (((ProbabilityMeasure.continuous_integral_continuousMap f).tendsto
    _).comp ht) ?_
  filter_upwards [eventually_ge_atTop (4*s)] with m hm
  have H : Family (box m) (fun _ : Unit => box (4*s)) (fun _ => box r)
      (fun _ => cubeWall (4*s)) :=
    ⟨fun _ => Critical.Cut.box_subset hm, fun _ _ hij => (hij (Subsingleton.elim _ _)).elim,
      fun _ => Critical.Cut.box_subset (by omega),fun _ => Finset.sdiff_subset,
      fun _ => (cube_disjoint hs).mono_left (Critical.Cut.box_subset hr),
      fun _ => Finset.inter_subset_left.trans (cube_inside (by omega))⟩
  simpa only [Fintype.prod_unique, freeCube] using!
    H.estimate NonGaussian.Threshold.betaChi_pos.le ⟨0,WallGate.origin_mem _⟩
      (C := fun _ => C) (F := fun _ => F) (fun _ => hC) (fun _ => hc)
      (fun _ => hf) (fun _ => hn) (fun _ => hl)

/-- The two separated wall factors can be estimated down to radius two. -/
theorem two_costs (ht : Current.BoundedTwist) :
    ∃ C A, Displacement.Posterior.Costs 2 C A := by
  obtain ⟨H,_,hb⟩ := Angle.uniformCross_inner_of_boundedTwist ht
  refine ⟨Real.exp (2*H),Real.exp (2*(125*H)),le_rfl,Real.exp_pos _,Real.exp_pos _,
    fun r hr => (hb r hr).cost (cube_disjoint (by omega)),?_⟩
  intro r hr m _
  refine (Angle.uniformCross_annulus (by omega) (hb r hr) _ _
    (fun _ hx => (Finset.mem_sdiff.mp hx).2)).cost ?_
  exact Finset.disjoint_left.mpr fun _ hx hy => (Finset.mem_sdiff.mp hx).2
    (Critical.Cut.box_subset (by omega) (Finset.mem_sdiff.mp hy).1)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Period.Compare
end
