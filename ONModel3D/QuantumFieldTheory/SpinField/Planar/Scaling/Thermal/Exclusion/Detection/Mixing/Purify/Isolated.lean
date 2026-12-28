module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Purify.Smoothing

/-! Select one true local contraction for each member of a
positive priced family. A fixed physical square suffices at each
given accuracy, even for unbounded amplitudes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Purify

open Filter
open ContinuousLinearMap (adjoint)
open scoped Classical InnerProductSpace Topology
open Detection.Positive (Extension ProductState)
open Positive.Cross.Plane (State embed heat)
open Positive.Disk (extension origin project0)
open Positive.Disk.Split (Outside)
open Positive.Square (Map)
open MeasureTheory StatisticalMechanics PhaseDiagram
open Wall (Observable vacuum)
open Positive.Cross (wave)
open Stiffness.Markov (reindex)
open Stress.Fixed (IsBoundedObservable prediction)
open Stress.Fixed.Construction.WallGate (cost_inner)
open Stress.Fixed.Shell (mirror_le_prediction_bounded)
open Selection.Threshold (Fiber)
open Positive.Cross (Space Frame)
open Positive.Cross.Plane (stable)

variable {ι : Type*} {l : Filter ι} {P : Fiber} {C : Frame P l}
    {N p r : ι → ℕ} {a b t U B : ℝ} {J : ℕ}

/-- Exterior projection error, uniform in the number of layers
and in the height of the observable. -/
def Isolated : Prop :=
  ∀ U > (0:ℝ), ∀ δ > (0:ℝ), ∃ m n : ℕ, ∀ r ≥ n, ∀ p ≥ 16*r, ∀ h ≥ m*p,
    ∀ hh : 1 ≤ h, ∀ X : Observable, DependsOn X (box r : Set Site) →
    (∀ σ, 0 ≤ X σ) → prediction X r ≤ U → OutsideBound hh (read p X) δ

theorem covers (hn : Tendsto N l atTop) (ht : 0 < t)
    (hp : Tendsto (fun i => (p i:ℝ)/N i) l (𝓝 t)) (m : ℕ) :
    ∃ a > (0:ℝ), ∀ᶠ i in l, m*p i ≤ side a (N i) := by
  refine ⟨(m+1)*t,by positivity,?_⟩
  filter_upwards [hn.eventually_gt_atTop 0,hp.eventually_le_const
    (show t < 2*t by linarith only [ht])] with i hi hu
  have hm : (m:ℝ) ≤ m+1 := by simp
  have hv := (div_le_iff₀ (by positivity : (0:ℝ) < N i)).mp hu
  refine le_trans ?_ (le_max_right 1 _)
  unfold Positive.size
  refine (Nat.cast_le (α := ℝ)).mp (le_trans ?_ (Nat.le_ceil _))
  rw [Nat.cast_mul]
  exact (mul_le_mul hm hv (by positivity) (by positivity)).trans_eq (by ring)

theorem grows (hn : Tendsto N l atTop) (hb : 0 < b)
    (hr : Tendsto (fun i => (r i:ℝ)/N i) l (𝓝 b)) : Tendsto r l atTop := by
  apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
  refine (hr.pos_mul_atTop hb (tendsto_natCast_atTop_atTop.comp hn)).congr' ?_
  filter_upwards [hn.eventually_gt_atTop 0] with i hi
  exact div_mul_cancel₀ _ (by positivity)

theorem Isolated.column_bound (h : Isolated) (ht : Current.BoundedTwist)
    (hn : Tendsto N l atTop) (hr : Tendsto r l atTop)
    (hs : 0 < t) (hp : Tendsto (fun i => (p i:ℝ)/N i) l (𝓝 t))
    (hd : ∀ᶠ i in l, 16*r i ≤ p i)
    {W : ι → Observable} (hu : 0 < U)
    (hw : ∀ᶠ i in l, DependsOn (W i) (box (r i) : Set Site) ∧
      (∀ σ, 0 ≤ W i σ) ∧ prediction (W i) (r i) ≤ U) {ε : ℝ} (he : 0 < ε) :
    ∃ a > (0:ℝ), ∃ B > (0:ℝ), ∃ T : ∀ i, Map (side a (N i)),
      (∀ i, ‖T i‖ ≤ B) ∧
      ∀ᶠ i in l, ‖read (p i) (W i) - column a (N i) (T i)‖ < ε := by
  obtain ⟨m,n,hm⟩ := h _ hu (ε^2/2) (by positivity)
  obtain ⟨a,ha,hc⟩ := covers hn hs hp m
  obtain ⟨D,hD,hb⟩ := read_bound ht
  let Good (i : ι) (T : Map (side a (N i))) :=
    ‖T‖ ≤ D*U ∧ ‖read (p i) (W i) - column a (N i) T‖ < ε
  have hg : ∀ᶠ i in l, ∃ T, Good i T := by
    filter_upwards [hr.eventually_ge_atTop 2,hr.eventually_ge_atTop n,
      hw,hc,hd] with i h₂ hi hw' hc' hd'
    obtain ⟨T,hT,he'⟩ := (hm _ hi _ hd' _ hc' (side_pos ..) _ hw'.1
      hw'.2.1 hw'.2.2).localize he (half_lt_self (by positivity))
    exact ⟨T,hT.trans ((hb _ h₂ _ (by omega) _ hw'.1).trans
      (mul_le_mul_of_nonneg_left hw'.2.2 hD.le)),he'⟩
  let T (i : ι) := if h : ∃ T, Good i T then h.choose else 0
  refine ⟨a,ha,D*U,by positivity,T,fun i => ?_,?_⟩
  · unfold T
    split
    · next h => exact h.choose_spec.1
    · rw [norm_zero]
      positivity
  filter_upwards [hg] with i hi
  rw [show T i = hi.choose from dite_eq_left hi]
  exact hi.choose_spec.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Purify
