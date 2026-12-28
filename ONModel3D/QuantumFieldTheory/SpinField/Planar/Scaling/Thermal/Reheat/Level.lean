module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Trace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Arm
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.SelectionSpace

/-! The compact invariant equality set for the full family. This
set contains every limit at either end of an orbit of finite angular
cost. It is defined by closed inequalities on finite arms. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

open Critical Filter MeasureTheory NonGaussian StatisticalMechanics.PhaseDiagram
open Critical.Drop (axial)
open scoped Topology

open Equator (equality fixed)
open Equator.Law (Evolution Axis)
open Critical.Interaction (Scales)
open Infrared (zoom)

def level (S : LatticeFamily) (f : ℕ → FieldLaw 2 → ℝ) : Set (FieldLaw 2) :=
  {P | P ∈ family S ∧ ∀ t : ℝ, ∀ n : ℕ, f n (action t P) ≤ 0}

variable {S : LatticeFamily} {P Q : FieldLaw 2} {G : ℝ → ℝ} {s : ℕ → ℝ}
  {η c C Δ : ℝ} {f : ℕ → FieldLaw 2 → ℝ}

theorem level_subset : level S f ⊆ family S := fun _ h => h.1

theorem level_equality (hP : P ∈ level S f) : P ∈ equality (level S f) action (deficit f) :=
  ⟨hP, fun t => deficit_eq_zero.mpr (hP.2 t)⟩

theorem Growth.level_mem (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) (hC : 0 < C)
    (hS : IsRawField S) (hP : P ∈ level S f) (r : ℝ) :
    action r P ∈ level S f := by
  refine ⟨hg.action_mem hη hc hC hS hP.1 r, fun t => ?_⟩
  rw [← hg.action_add hη hc hC hS hP.1]
  exact hP.2 (t + r)

theorem Growth.compact_level (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) (hC : 0 < C)
    (hS : IsRawField S) (hf : ∀ n, ContinuousOn (f n) (family S)) : IsCompact (level S f) := by
  have := OrderedPhase.fieldLaw_t2Space 2
  have hk := hg.compact_family hη hc hS
  refine hk.of_isClosed_subset ?_ level_subset
  have he : level S f = ⋂ t : ℝ, ⋂ n, {P | P ∈ family S ∧ f n (action t P) ≤ 0} := by
    ext P
    simp only [level, Set.mem_ofPred_eq, Set.mem_iInter, forall_and, forall_const]
  rw [he]
  refine isClosed_iInter fun t => isClosed_iInter fun n => hk.isClosed.isClosed_le
    ((hf n).comp (hg.continuousOn_action hη hc hC hS t) ?_) continuousOn_const
  exact fun _ hP => hg.action_mem hη hc hC hS hP t

theorem Growth.level_evolution (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) (hC : 0 < C)
    (hS : IsRawField S) : Evolution (level S f) action (fun _ => 0) (deficit f) := by
  have he (Y) (hY : Y ∈ level S f) := (level_equality hY).2
  refine ⟨⟨fun _ hY => hg.level_mem hη hc hC hS hY,
    fun _ _ => (deficit_bounds _ _).1, ?_, ?_, ?_⟩,
    fun _ hY => hg.action_zero hη hc hS hY.1, fun _ hY => hg.action_add hη hc hC hS hY.1,
    fun t => (hg.continuousOn_action hη hc hC hS t).mono level_subset,
    upperSemicontinuousOn_const⟩
  · intro Y hY t ht
    exact ((he Y hY t).le.not_gt ht).elim
  · intro Y hY a b
    simp only [he Y hY]
    exact intervalIntegrable_const
  · intro Y hY t
    simp [he Y hY]

theorem Orbit.end_mem (ho : Orbit P G η) (hg : Growth η c C) (hc : 0 < c)
    (hS : IsRawField S) (hm : ∀ t, flow P G t ∈ family S)
    (ha : Angular P G (deficit f)) (hs : Tendsto (fun i => |s i|) atTop atTop)
    (hl : HasFieldLimit atTop (flow P G ∘ s) Q) : Q ∈ level S f :=
  ⟨hg.closed_limit ho.strict.gap hc hS (fun i => hm (s i)) hl.1,
    fun t => deficit_eq_zero.mp (ho.flat ha hs hl t)⟩

theorem Growth.fixed_of_scales (hg : Growth η c C) (hη : 0 < η) (hc : 0 < c) (hC : 0 < C)
    (hS : IsRawField S) (hP : P ∈ family S) (hd : Scales P Δ) (t : ℝ) : action t P = P := by
  have ho := hg.orbit hη hc hC hS hP
  have h₀ := hg.action_zero hη hc hS hP
  obtain ⟨b, a, z, h⟩ := hP
  rw [action, flow, Real.exp_zero] at h₀
  have hl : HasFieldLimit atTop (fun _ : ℕ => zoom P (profile P) 1) P := by
    rw [h₀]
    refine ⟨tendsto_const_nhds, fun n f => ?_⟩
    have hf := (h.field.2 n f).1
    exact ⟨hf, fun _ => hf, tendsto_const_nhds⟩
  have hp := ho.tests.profile_scale (s := fun _ => 1) (Eventually.of_forall fun _ => one_pos)
    hl (h.profile_one hS hg hη hc) hd (Real.exp_pos t)
  unfold action flow zoom
  rw [hp]
  exact Infrared.zoom_fixed hd (Real.exp_pos t)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat
