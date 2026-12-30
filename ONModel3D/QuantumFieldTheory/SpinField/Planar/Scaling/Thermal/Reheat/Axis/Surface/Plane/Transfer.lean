module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Embedding
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Markov
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Energy.Perturb

/-! Transfer through the actual sample spaces on a fixed row. Strong
convergence of the alignment permits any finite number of iterations
on that row, with no uniform bound on that number across rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Length (Band)
open scoped Topology InnerProductSpace

open Ultra
open Light.Plane (vector_of_row_error)

variable (β : Band)

def transfer (p : Index) : Wave.Layer p →L[ℂ] Wave.Layer p :=
  (restrict β p).comp ((step β).comp (restrict β p).adjoint)

theorem transfer_positive (p : Index) : (transfer β p).IsPositive :=
  (step_positive β).conj_adjoint (restrict β p)

theorem transfer_norm (p : Index) : ‖transfer β p‖ ≤ 1 := by
  refine ((restrict β p).opNorm_comp_le ((step β).comp (restrict β p).adjoint)).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (restrict_bound β p)).trans ?_)
  exact ((step β).opNorm_comp_le _).trans ((mul_le_of_le_one_right
    (norm_nonneg _) (back_bound β p)).trans (step_norm β))

set_option maxHeartbeats 520000 in
theorem transfer_error (p : Index) (x : Whole β) (y : Wave.Layer p) :
    ‖transfer β p y - restrict β p (step β x)‖ ≤
      ‖y - restrict β p x‖ + ‖(restrict β p).adjoint (restrict β p x) - x‖ := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (transfer β p (restrict β p x)) _).trans
    (add_le_add ?_ ?_)
  · rw [← map_sub]
    exact ((transfer β p).le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (transfer_norm β p))
  · change ‖restrict β p (step β ((restrict β p).adjoint (restrict β p x))) - _‖ ≤ _
    rw [← map_sub,← map_sub]
    exact (((restrict β p).le_opNorm _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (restrict_bound β p))).trans
      (((step β).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (step_norm β)))

set_option maxHeartbeats 520000 in
theorem transfer_power (l : Filter ℕ) (x : Whole β) (m : ℕ) :
    Tendsto (fun p => ‖(transfer β p ^ m) (restrict β p x) - restrict β p ((step β ^ m) x)‖)
      (mesh l) (𝓝 0) := by
  induction m with
  | zero => simp [tendsto_const_nhds]
  | succ m ih =>
    have ht := ih.add (tendsto_iff_norm_sub_tendsto_zero.mp (return_limit β l ((step β ^ m) x)))
    rw [add_zero] at ht
    refine squeeze_zero (fun _ => norm_nonneg _) (fun p => ?_) ht
    simpa only [pow_succ',mul_apply_eq_comp] using
      transfer_error β p ((step β ^ m) x) ((transfer β p ^ m) (restrict β p x))

variable {U : Ultrafilter ℕ} {V : Ultrafilter Index} {t : ℕ → ℝ}
    (b : ℕ → Band) (hv : (V : Filter Index) ≤ mesh U) (ht : Tendsto t U atTop)

def wholePower (m : ℕ → ℕ) : operators (family b) :=
  ⟨fun i => step (b i) ^ m i,1,fun i => Energy.contract_pow (step_norm (b i)) (m i)⟩

def layerPower (m : ℕ → ℕ) : operators Wave.Layer :=
  ⟨fun p => transfer (b p.1) p ^ m p.1,1,fun p => Energy.contract_pow (transfer_norm (b p.1) p) (m p.1)⟩

set_option maxHeartbeats 520000 in
theorem power_vector (m : ℕ → ℕ) (x : sections (family b)) :
    operator V (layerPower b m) (embed b hv (vector U x)) =
      embed b hv (operator U (wholePower b m) (vector U x)) := by
  rw [embed_vector,operator_vector,operator_vector,embed_vector]
  apply vector_of_row_error hv
  intro i
  refine (transfer_power (b i) (pure i) (x.val i) (m i)).congr' ?_
  refine eventually_mesh.mpr (eventually_pure.mpr ?_)
  refine .of_forall fun n => .of_forall fun k => ?_
  simp only [act_apply,push_apply,layerPower,wholePower]

theorem power_embed (m : ℕ → ℕ) (x : Ultra.Space U (family b)) :
    operator V (layerPower b m) (embed b hv x) = embed b hv (operator U (wholePower b m) x) :=
  (dense_vector U (E := family b)).induction_on (p := fun y =>
    operator V (layerPower b m) (embed b hv y) = embed b hv (operator U (wholePower b m) y)) x
    (isClosed_eq ((operator V (layerPower b m)).continuous.comp (embed b hv).continuous)
      ((embed b hv).continuous.comp (operator U (wholePower b m)).continuous))
    (power_vector b hv m)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane
end
