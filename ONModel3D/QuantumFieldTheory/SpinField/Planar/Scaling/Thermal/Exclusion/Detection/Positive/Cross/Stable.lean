module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Plane.Time
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Embed

/-! After one step, every plane representation lies on the observed
Gibbs plane. The timing estimate therefore applies to all the boards,
without changing the signed vector used on any board. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Function
open scoped Classical Topology
open Mixing (transition transition_image_pow transition_embed_pow transition_range transition_bound)

variable {ι : Type*} {l : Filter ι} {N u v : ι → ℕ} {B t : ℝ}

theorem stepped (ht : 0 < t) (hu : Tendsto (fun i => (u i : ℝ) / N i) l (𝓝 t)) :
    ∀ᶠ i in l, 1 ≤ u i := by
  filter_upwards [hu.eventually_const_lt ht] with i hi
  by_contra! he
  rw [show u i = 0 by omega,Nat.cast_zero,zero_div] at hi
  exact lt_irrefl _ hi

theorem previous (hn : Tendsto N l atTop) (ht : 0 < t)
    (hu : Tendsto (fun i => (u i : ℝ) / N i) l (𝓝 t)) :
    Tendsto (fun i => ((u i - 1 : ℕ) : ℝ) / N i) l (𝓝 t) := by
  have h : Tendsto (fun i => 1 / (N i : ℝ)) l (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp hn)
  have hs := hu.sub h
  rw [sub_zero] at hs
  refine hs.congr' ?_
  filter_upwards [stepped ht hu] with i hi
  rw [Nat.cast_sub hi,Nat.cast_one,sub_div]

private theorem forward {n : ℕ} (hn : 1 ≤ n) {x : Space} {y : Plane.State}
    (h : transition x = Plane.embed y) :
    (transition^n) x = Plane.embed (Plane.evolve (n-1) y) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [pow_succ]
  change (transition^k) (transition x) = _
  rw [h,transition_embed_pow]
  rfl

theorem transition_stable {x : ι → Space} (hn : Tendsto N l atTop) (ht : 0 < t)
    (hu : Tendsto (fun i => (u i : ℝ) / N i) l (𝓝 t))
    (hv : Tendsto (fun i => (v i : ℝ) / N i) l (𝓝 t))
    (hb : ∀ᶠ i in l, ‖x i‖ ≤ B) :
    Tendsto (fun i => dist ((transition^u i) (x i)) ((transition^v i) (x i))) l (𝓝 0) := by
  choose y hy using fun i => transition_range (x i)
  have h : ∀ᶠ i in l, ‖y i‖ ≤ B := by
    filter_upwards [hb] with i hi
    rw [← Plane.embed.norm_map,← hy]
    exact (transition.le_of_opNorm_le transition_bound _).trans ((one_mul _).trans_le hi)
  refine (Plane.stable (u := fun i => u i - 1) (v := fun i => v i - 1)
    hn ht (previous hn ht hu) (previous hn ht hv) h).congr' ?_
  filter_upwards [stepped ht hu,stepped ht hv] with i hi hi'
  rw [forward hi (hy i),forward hi' (hy i),Plane.embed.isometry.dist_eq]

variable {a : ℝ} {b : Board l N a} {F : b.Action}

private theorem leg_norm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (d : Bool) {T : H →L[ℝ] H} (h : ‖T‖ ≤ 1) (x : H) :
    ‖leg d T x‖ ≤ ‖x‖ := by
  cases d
  · exact (T.le_of_opNorm_le h _).trans_eq (one_mul _)
  · have ha : ‖ContinuousLinearMap.adjoint T‖ ≤ 1 :=
      (LinearIsometryEquiv.norm_map _ _).trans_le h
    exact ((ContinuousLinearMap.adjoint T).le_of_opNorm_le ha _).trans_eq (one_mul _)

theorem vector_stable (hn : Tendsto N l atTop) (ht : 0 < t)
    (hu : Tendsto (fun i => (u i : ℝ) / N i) l (𝓝 t))
    (hv : Tendsto (fun i => (v i : ℝ) / N i) l (𝓝 t))
    (hb : ∀ᶠ i in l, ‖b.v 0 i‖ ≤ B) (hf : ∀ᶠ i in l, ‖F i‖ ≤ 1) :
    Tendsto (fun i => dist (vector b F i (u i)) (vector b F i (v i))) l (𝓝 0) := by
  let x := fun i => image (b.rep i) (leg (b.reverse i) (F i) (b.v 0 i))
  have h : ∀ᶠ i in l, ‖x i‖ ≤ B := by
    filter_upwards [hb,hf] with i hi hi'
    unfold x
    rw [image_norm]
    exact (leg_norm _ hi' _).trans hi
  refine (transition_stable hn ht hu hv h).congr fun i => ?_
  simp only [x,transition_image_pow,vector]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross
end
