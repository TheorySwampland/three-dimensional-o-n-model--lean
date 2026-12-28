module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Purity

/-! Passing to a finer array of the original lattices leaves the
exterior test estimate unchanged. The new observations can depend on
all of the additional indices. -/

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
open Stress.Fixed (Observable)
open ContinuousLinearMap (adjoint)
open scoped InnerProductSpace

variable {ι κ : Type*} {l : Filter ι} {m : Filter κ} {f : κ → ι} {P : Fiber}
    {C D : Frame P l} {p r : ι → ℕ} {x y : P.E} {B : ℝ}

def pull (C : Frame P l) (hf : Tendsto f m l) : Frame P m where
  lift j := C.lift (f j)
  norm z := (C.norm z).comp hf

theorem PositivePlane.pullback (h : PositivePlane C) (hf : Tendsto f m l) :
    PositivePlane (pull C hf) := by
  intro z hz
  obtain ⟨w,hw,he⟩ := h z hz
  exact ⟨w ∘ f,hf.eventually hw,he.comp hf⟩

theorem Advances.pullback (h : Advances C D p x y) (hf : Tendsto f m l) :
    Advances (pull C hf) (pull D hf) (p ∘ f) x y := Tendsto.comp h hf

theorem Advances.contract [l.NeBot] (h : Advances C D p x y) : ‖y‖ ≤ ‖x‖ := by
  have ht := (C.norm x).add h
  rw [add_zero] at ht
  refine le_of_tendsto_of_tendsto (D.norm y) ht (.of_forall fun i => ?_)
  have hk := Positive.heat_le transition_bound (C.lift i x) 0 (p i)
  rw [map_zero,dist_zero_right,dist_zero_right] at hk
  dsimp only
  rw [dist_eq_norm,norm_sub_rev]
  exact (sub_le_iff_le_add'.mp (norm_sub_norm_le _ _)).trans (add_le_add hk le_rfl)

theorem empty_price {U : ℝ} (hu : 0 < U) (k : ℕ) :
    IsBoundedObservable 0 ∧ DependsOn (0:Observable) (box k : Set Site) ∧
      prediction 0 k ≤ U := by
  have h := Stress.Fixed.prediction_smul (0:ℝ) (0:Observable) k
  rw [zero_smul,abs_zero,zero_mul] at h
  exact ⟨.of_continuous continuous_const,fun _ _ _ => rfl,h.trans_le hu.le⟩

theorem Tested.pullback [CompleteSpace P.E] {T : P.E →L[ℝ] P.E}
    (h : Tested C T r p B) (hf : Tendsto f m l) :
    Tested (pull C hf) T (r ∘ f) (p ∘ f) B := by
  classical
  obtain ⟨Z,hZ,h⟩ := h
  refine ⟨Z,hZ,fun X U hU hx z hz ε hε => ?_⟩
  let Bad (i : ι) (Y : Observable) :=
    (IsBoundedObservable Y ∧ DependsOn Y (box (r i) : Set Site) ∧ prediction Y (r i) ≤ U) ∧
      B*U * ‖adjoint T z‖ + ε < |⟪borel (p i) Y,C.lift i z⟫_ℝ|
  let Y (i : ι) := if g : ∃ W, Bad i W then g.choose else 0
  have hy : Priced l r Y U := by
    refine .of_forall fun i => ?_
    unfold Y
    split
    · rename_i g
      exact g.choose_spec.1
    exact empty_price hU _
  filter_upwards [hx,hf.eventually (h Y _ hU hy z hz _ hε)] with j hj he
  by_contra! hn
  have g : ∃ W, Bad (f j) W := ⟨X j,hj,hn⟩
  have hb : Bad (f j) (Y (f j)) := by
    rw [show Y (f j) = g.choose from dite_eq_left g]
    exact g.choose_spec
  exact hb.2.not_ge he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing
