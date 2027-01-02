module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Ray.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.CenterDerivative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Turn
import Mathlib.Tactic.FinCases

/-! The smooth central magnetic insertion agrees with the ordinary one-point state off the origin. Its dilation and rotation laws extend through the center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Ray

open Critical QFTInfra.Foundation QFTInfra.CFT Filter
open Stress.Geometry
open Stress.Insertion.Radial
open Complex (I)
open scoped Topology ContDiff RealInnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : E → ℂ} {x a b : E} {k : ℕ} {c : ℂ}
variable {G : ScalarStressKernel 2 (Fin 2)} {Δ d : ℝ} {m i : Fin 2} {n : ℕ}
    {p : Point 2} {z : Config 2 n}
variable (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)

open Stress.WardFlux (magneticState magneticState_smooth single_inside)
open Stress.WardFlux.Plane (inner_localState)

theorem single_good (hn : p ≠ 0) (hp : radius p < 1) : Good ![p] := by
  refine ⟨Function.injective_of_subsingleton _,?_,?_⟩
  · intro i
    fin_cases i
    exact hn
  intro i
  fin_cases i
  exact hp

theorem single_state (i : Fin 2) (hn : p ≠ 0) (hp : radius p < 1) :
    magneticState hc i p = state G Δ ![i] ![p] := by
  apply inner_vector_ext
  intro a
  rw [vector_eq_state,real_inner_comm _ (state G Δ ![i] _),inner_state hc _ a.good _
    (single_good hn hp),magneticState,inner_localState hc _ (single_inside hp) _ a.good]
  change _ = _ * G _ (Sum.inl ∘ Fin.append a.label ![i]) _
  rw [Stress.Insertion.Radial.map_append]
  have h : (Sum.inl : Fin 2 → Fin 2 ⊕ Stress.Tensor) ∘ ![i] = ![Sum.inl i] := by
    funext j
    fin_cases j
    rfl
  rw [h]
  rfl

theorem extend {H : Type*} [TopologicalSpace H] [T2Space H]
    {u v : Point 2 → H} (hp : radius p < 1) (hu : ContinuousAt u p) (hv : ContinuousAt v p)
    (h : ∀ q, q ≠ 0 → radius q < 1 → u q = v q) : u p = v p := by
  by_cases hn : p = 0
  · subst p
    have hu' := hu.continuousWithinAt (s := {0}ᶜ)
    have hv' := hv.continuousWithinAt (s := {0}ᶜ)
    refine tendsto_nhds_unique (hu'.tendsto.congr' ?_) hv'.tendsto
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (continuous_radius.continuousAt.eventually_lt_const hp)] with x hx hx'
    exact h x hx hx'
  exact h p hn hp

include hb in
theorem scale_center (i : Fin 2) {t : ℝ} (ht : UnitRadius t) (hp : radius p < 1) :
    flow G Δ t (magneticState hc i p) = t^Δ • magneticState hc i (t • p) := by
  refine extend (u := fun x => flow G Δ t (magneticState hc i x))
    (v := fun x => t^Δ • magneticState hc i (t • x)) hp
    ((flow G Δ t).continuous.continuousAt.comp (magneticState_smooth hc i hp).continuousAt)
    ((continuousAt_const (y := t^Δ)).smul ((magneticState_smooth hc i (shrink ht hp)).continuousAt.comp
      (f := fun y => t • y)
      ((continuousAt_const (y := t)).smul continuousAt_id))) ?_
  intro q hn hq
  rw [single_state hc i hn hq,single_state hc i (smul_ne_zero ht.1.ne' hn) (shrink ht hq),
    flow_state hc hb ht _ (single_good hn hq),energy,pow_one]
  have he : t • ![q] = ![t • q] := by funext j; fin_cases j; rfl
  rw [he]

theorem rotate_center (i : Fin 2) (t : ℝ) (hp : radius p < 1) :
    Stress.Insertion.Radial.turn G Δ 0 1 t (magneticState hc i p) = magneticState hc i (rotation t p) := by
  have ht : radius (rotation t p) < 1 := by rwa [rotation_radius]
  refine extend (u := fun x => Stress.Insertion.Radial.turn G Δ 0 1 t (magneticState hc i x))
    (v := fun x => magneticState hc i (rotation t x)) hp
    ((Stress.Insertion.Radial.turn G Δ 0 1 t).continuous.continuousAt.comp (magneticState_smooth hc i hp).continuousAt)
    ((magneticState_smooth hc i ht).continuousAt.comp (rotation t).continuous.continuousAt) ?_
  intro q hn hq
  have hn' : rotation t q ≠ 0 := by
    intro he
    have ha := rotation_radius t q
    rw [he] at ha
    exact (radius_pos hn).ne' (by simpa [radius] using ha.symm)
  rw [single_state hc i hn hq,single_state hc i hn' (by rwa [rotation_radius]),
    turn_state hc (by decide : (0:Fin 3) ≠ 1) _ _ (single_good hn hq)]
  have he : plane 0 1 t ∘ ![q] = ![rotation t q] := by
    rw [rotation_apply]
    funext j
    fin_cases j
    rfl
  rw [he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Ray
end
