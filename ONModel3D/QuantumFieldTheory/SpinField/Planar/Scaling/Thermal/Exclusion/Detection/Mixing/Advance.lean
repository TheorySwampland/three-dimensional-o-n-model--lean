module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Transition

/-! A tested transition extends from individual heat levels to the
full physical space by contraction. The distance between the actual
lattice planes can depend on the lattice index. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing

open MeasureTheory Filter StatisticalMechanics PhaseDiagram
open Stress.Fixed (IsBoundedObservable prediction)
open Wall (vacuum)
open NonGaussian (betaChi)
open scoped Topology

open Selection.Threshold (Fiber level)
open Positive.Cross (Frame wave)
open Wall (Observable)
open scoped InnerProductSpace

variable {ι : Type*} {l : Filter ι} {P : Fiber} {C D : Frame P l} {n p : ι → ℕ}
    {x y u v : P.E}

def Advances (C D : Frame P l) (n : ι → ℕ) (x y : P.E) : Prop :=
  Tendsto (fun i => dist ((transition^(n i)) (C.lift i x)) (D.lift i y)) l (𝓝 0)

theorem Advances.add (h : Advances C D n x y) (h' : Advances C D n u v) :
    Advances C D n (x+u) (y+v) := by
  have ht := Tendsto.add h h'
  rw [zero_add] at ht
  refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) ht
  rw [map_add,map_add,map_add]
  rw [dist_eq_norm,dist_eq_norm,dist_eq_norm,add_sub_add_comm]
  exact norm_add_le ..

theorem Advances.sum {κ : Type*} {X Y : κ → P.E}
    (h : ∀ j, Advances C D n (X j) (Y j)) (s : Finset κ) :
    Advances C D n (∑ j ∈ s, X j) (∑ j ∈ s, Y j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty,Advances,map_zero,dist_self,tendsto_const_nhds]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj,Finset.sum_insert hj]
    exact (h j).add ih

theorem Advances.of_limit {κ : Type*} {m : Filter κ} [m.NeBot] {X Y : κ → P.E}
    (hx : Tendsto X m (𝓝 x)) (hy : Tendsto Y m (𝓝 y))
    (h : ∀ j, Advances C D n (X j) (Y j)) :
    Advances C D n x y := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have ht := ((tendsto_const_nhds (x := x)).sub hx).norm.add (hy.sub (tendsto_const_nhds (x := y))).norm
  rw [sub_self,sub_self,norm_zero,zero_add] at ht
  obtain ⟨j,hj⟩ := (ht.eventually_lt_const hε).exists
  have hk := ((C.norm (x-X j)).add (h j)).add (D.norm (Y j-y))
  rw [add_zero] at hk
  filter_upwards [hk.eventually_lt_const hj] with i hi
  rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg]
  refine lt_of_le_of_lt ?_ hi
  rw [map_sub,map_sub,← dist_eq_norm,← dist_eq_norm]
  refine (dist_triangle _ (D.lift i (Y j)) _).trans (add_le_add ?_ le_rfl)
  exact (dist_triangle _ _ _).trans
    (add_le_add (Positive.heat_le transition_bound _ _ _) le_rfl)

theorem Advances.observed {X : ι → Observable} (h : Advances C D n x y)
    (hs : ∀ᶠ i in l, DependsOn (X i) (box (p i) : Set Site)) (hx : Observed C X p x) :
    Observed D X (fun i => p i + n i) y := by
  have ht := hx.strong.add h
  rw [add_zero] at ht
  have hh : Tendsto (fun i => dist (wave (p i+n i) (X i)) (D.lift i y)) l (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ ht
    filter_upwards [hs] with i hi
    rw [transition_pow (below_plane hi le_rfl)]
    exact (dist_triangle _ _ _).trans
      (add_le_add (Positive.heat_le transition_bound _ _ _) le_rfl)
  refine ⟨(D.norm y).congr_dist ?_,?_⟩
  · refine squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) hh
    rw [dist_comm,Real.dist_eq,dist_eq_norm]
    exact abs_norm_sub_norm_le ..
  rw [← real_inner_self_eq_norm_sq]
  exact Positive.Cross.inner_move (D.product y y) hh (D.norm y)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing
