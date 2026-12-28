module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Riesz

/-! A uniformly bounded family of lattice plane vectors has a unique
weak physical projection along any ultrafilter. Approximation by physical
vectors promotes this to convergence in distance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing

open MeasureTheory Filter StatisticalMechanics PhaseDiagram
open Stress.Fixed (IsBoundedObservable prediction)
open Wall (vacuum)
open NonGaussian (betaChi)
open scoped Topology

open Selection.Threshold (Fiber)
open Positive.Cross (Frame Space)
open scoped InnerProductSpace

variable {ι : Type*} {u : Ultrafilter ι} {l : Filter ι} {P : Fiber}
    {V : ι → Space} {A : ℝ} {η : P.E}

def Projection (C : Frame P l) (V : ι → Space) (η : P.E) : Prop :=
  ∀ z : P.E, Tendsto (fun i => ⟪V i,C.lift i z⟫_ℝ) l (𝓝 ⟪η,z⟫_ℝ)

def Approximable (C : Frame P l) (V : ι → Space) : Prop :=
  ∀ ε > (0:ℝ), ∃ z : P.E, ∀ᶠ i in l, dist (V i) (C.lift i z) ≤ ε

private theorem scalar_limit {f : ι → ℝ} {a : ℝ}
    (h : ∀ᶠ i in u, |f i| ≤ a) :
    Tendsto f (u : Filter ι) (𝓝 (limUnder (u : Filter ι) f)) := by
  have hm : Set.Icc (-a) a ∈ u.map f := Ultrafilter.mem_map.mpr (h.mono fun _ hi => abs_le.mp hi)
  obtain ⟨x,_,hx⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hm
  exact tendsto_nhds_limUnder ⟨x,hx⟩

theorem project [CompleteSpace P.E] (C : Frame P (u : Filter ι))
    (ha : 0 ≤ A) (h : ∀ᶠ i in u, ‖V i‖ ≤ A) :
    ∃ η : P.E, ‖η‖ ≤ A ∧ Projection C V η := by
  let L (z : P.E) := limUnder (u : Filter ι) (fun i => ⟪V i,C.lift i z⟫_ℝ)
  have ht (z : P.E) : Tendsto (fun i => ⟪V i,C.lift i z⟫_ℝ) (u : Filter ι) (𝓝 (L z)) := by
    refine scalar_limit (a := A * (‖z‖+1)) ?_
    filter_upwards [h,(C.norm z).eventually_le_const (lt_add_one _)] with i hi hj
    exact (abs_real_inner_le_norm ..).trans (mul_le_mul hi hj (norm_nonneg _) ha)
  let f : P.E →ₗ[ℝ] ℝ := {
    toFun := L
    map_add' := fun x y => tendsto_nhds_unique (ht (x+y))
      (((ht x).add (ht y)).congr fun i => by rw [map_add,inner_add_right])
    map_smul' := fun c x => tendsto_nhds_unique (ht (c • x))
      (((ht x).const_mul c).congr fun i => by rw [map_smul,real_inner_smul_right]) }
  have hf (z : P.E) : ‖f z‖ ≤ A * ‖z‖ := by
    rw [Real.norm_eq_abs]
    refine le_of_tendsto_of_tendsto (ht z).abs ((C.norm z).const_mul A) ?_
    filter_upwards [h] with i hi
    exact (abs_real_inner_le_norm ..).trans (mul_le_mul_of_nonneg_right hi (norm_nonneg _))
  let φ := f.mkContinuous A hf
  let e := InnerProductSpace.toDual ℝ P.E
  refine ⟨e.symm φ,?_,fun z => ?_⟩
  · rw [e.symm.norm_map]
    exact φ.opNorm_le_bound ha hf
  rw [InnerProductSpace.toDual_symm_apply]
  exact ht z

variable {C : Frame P l}

theorem Projection.strong [l.NeBot] (h : Projection C V η) (hv : Approximable C V) :
    Tendsto (fun i => dist (V i) (C.lift i η)) l (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have h₁ : 0 < ε/4 := by positivity
  obtain ⟨z,hz⟩ := hv _ h₁
  have he : ‖η-z‖ ≤ ε/4 := by
    have hb := (h (η-z)).sub (C.product z (η-z))
    rw [← inner_sub_left,real_inner_self_eq_norm_sq] at hb
    have hh : ‖η-z‖^2 ≤ ε/4 * ‖η-z‖ := by
      refine le_of_tendsto_of_tendsto hb ((C.norm (η-z)).const_mul _) ?_
      filter_upwards [hz] with i hi
      rw [← inner_sub_left]
      exact ((le_abs_self _).trans (abs_real_inner_le_norm ..)).trans
        (mul_le_mul_of_nonneg_right (by rwa [← dist_eq_norm]) (norm_nonneg _))
    rcases (norm_nonneg (η-z)).eq_or_lt with ha | ha
    · exact ha.symm.trans_le h₁.le
    rw [sq] at hh
    exact le_of_mul_le_mul_right hh ha
  filter_upwards [hz,(C.norm (η-z)).eventually_lt_const
    (he.trans_lt (by linarith : ε/4 < ε/2))] with i hi hj
  rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg]
  rw [map_sub,← dist_eq_norm,dist_comm] at hj
  exact (dist_triangle _ _ _).trans_lt ((add_le_add hi hj.le).trans_lt (by linarith))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing
