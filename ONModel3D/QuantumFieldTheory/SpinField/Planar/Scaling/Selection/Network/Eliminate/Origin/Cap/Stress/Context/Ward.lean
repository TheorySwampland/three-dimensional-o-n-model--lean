module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Context.Insert
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The Ward identity in the unit frame, tested on one word outside the unit
ball. The stress entry sits in the shell, where the cutoff varies, and the
mark is any finite table near the base point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction

open QFTInfra.Foundation QFTInfra.CFT Critical NonGaussian MeasureTheory Filter Metric
open Equator.Rigid (normalizedKernel)
open Planar.Stress (magneticExtension magneticExtension_spin)
open Planar.Stress.Insertion.Radial (Space Primary Eigen Good Word vector vector_eq_state)
open Planar.Stress.Insertion.Radial.Mirror (evaluate evaluate_smooth active values active_entry)
open Planar.Stress.WardFlux
open Planar.Stress.WardFlux.Single
open Planar.Stress.Visible.Spin (Family)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Thermal.Infrared.Energy (cut)
open Mobius Mobius.Table
open Selection.Letter.Packet.Field.Radial
open scoped Topology ContDiff RealInnerProductSpace

/-- The cutoff around the base point. -/
def collar : ContDiffBump base :=
  ⟨unit/1024,unit/512,by have := unit_pos; positivity,by have := unit_pos; linarith⟩

theorem collar_inside {x : Point 2} (hx : dist x base < unit/1024) : ⇑collar =ᶠ[𝓝 x] fun _ => 1 :=
  collar.eventuallyEq_one_of_mem_ball (mem_ball.mpr hx)

theorem collar_outside {x : Point 2} (hx : unit/512 < dist x base) : ⇑collar =ᶠ[𝓝 x] fun _ => 0 := by
  refine notMem_tsupport_iff_eventuallyEq.mp ?_
  rw [collar.tsupport_eq]
  exact fun h => (mem_closedBall.mp h).not_gt hx

theorem collar_gradient {y : Point 2} (hy : y ∉ shell) : fderiv ℝ collar y = 0 := by
  by_cases h : dist y base < unit/1024
  · rw [(collar_inside h).fderiv_eq,fderiv_const_apply]
  · have h₁ : unit/512 < dist y base := by
      by_contra hn
      exact hy ⟨mem_closedBall.mpr (not_lt.mp hn),h⟩
    rw [(collar_outside h₁).fderiv_eq,fderiv_const_apply]

variable {Q : FieldLaw 2} {Δ : ℝ} {n : ℕ}

/-- The positions of the outer word and of the mark. -/
def join (w : Word) (z : Config 2 n) (v : Point 2) : Config 2 (w.length + n) :=
  Fin.append (inversion ∘ w.point) fun k => z k + v

theorem outer_far (w : Word) (i : Fin w.length) : 1 < radius (inversion (w.point i)) := by
  have h : radius (inversion (w.point i)) = (radius (w.point i))⁻¹ := UniqueCFT.Kelvin.radius_inv (w.nonzero i)
  rw [h]
  exact (one_lt_inv₀ (Planar.Stress.Geometry.radius_pos (w.nonzero i))).mpr (w.inside i)

theorem mark_near {z v : Point 2} (hz : ‖z‖ < small) (hv : dist v base ≤ reach) :
    dist (z + v) base < unit/1024 := by
  have hu := unit_pos
  have h₁ : dist (z + v) base ≤ ‖z‖ + dist v base := by
    rw [dist_eq_norm,dist_eq_norm,add_sub_assoc]
    exact norm_add_le _ _
  unfold small at hz
  unfold reach at hv
  linarith only [h₁,hz,hv,hu]

theorem near_radius {x : Point 2} (hx : dist x base ≤ unit/512) : radius x < 1 := by
  have h := (near_base (hx.trans (by have := small_pos; linarith))).2
  rw [sub_zero] at h
  have hu : unit < 1 := by unfold unit; norm_num
  have hu' := unit_pos
  linarith only [h,hu,hu']

theorem join_injective (w : Word) {z : Config 2 n} (hz : Function.Injective z) (hs : ∀ k, ‖z k‖ < small)
    {v : Point 2} (hv : dist v base ≤ reach) : Function.Injective (join w z v) := by
  have hu := unit_pos
  have hne (i : Fin w.length) (k : Fin n) : inversion (w.point i) ≠ z k + v := fun h => by
    have h₁ := outer_far w i
    rw [h] at h₁
    exact h₁.not_gt (near_radius ((mark_near (hs k) hv).le.trans (by linarith only [hu])))
  intro i j hij
  cases i using Fin.addCases with
  | left i =>
    cases j using Fin.addCases with
    | left j =>
      simp only [join,Fin.append_left,Function.comp_apply] at hij
      exact congrArg _ (w.distinct (UniqueCFT.Kelvin.inv_bijective.1 hij))
    | right j =>
      simp only [join,Fin.append_left,Fin.append_right,Function.comp_apply] at hij
      exact (hne i j hij).elim
  | right i =>
    cases j using Fin.addCases with
    | left j =>
      simp only [join,Fin.append_left,Fin.append_right,Function.comp_apply] at hij
      exact (hne j i hij.symm).elim
    | right j =>
      simp only [join,Fin.append_right] at hij
      exact congrArg _ (hz (add_right_cancel hij))

theorem shell_injective (w : Word) {z : Config 2 n} (hz : Function.Injective z) (hs : ∀ k, ‖z k‖ < small)
    {v y : Point 2} (hv : dist v base ≤ reach) (hy : y ∈ shell) :
    Function.Injective (Fin.cons y (join w z v) : Config 2 (w.length+n+1)) := by
  refine Fin.cons_injective_iff.mpr ⟨?_,join_injective w hz hs hv⟩
  rintro ⟨i,hi⟩
  cases i using Fin.addCases with
  | left i =>
    simp only [join,Fin.append_left,Function.comp_apply] at hi
    have h₁ := outer_far w i
    rw [hi] at h₁
    exact h₁.not_gt (near_radius (mem_closedBall.mp hy.1))
  | right i =>
    simp only [join,Fin.append_right] at hi
    have h₁ := mark_near (hs i) hv
    rw [hi] at h₁
    exact hy.2 (mem_ball.mpr h₁)

/-- The factor of the reflected word. -/
def weight₀ (Δ : ℝ) (w : Word) : ℝ := ∏ k, (sphere 0 1 one_pos).weight (w.point k)^Δ

/-- A table inside the unit ball tested on a word. -/
theorem test_word (s : System Q Δ) (w : Word) {Z : Table} (hZ : Z ∈ Clean (Inner 0 1)) :
    ⟪Table.state (normalizedKernel Q) Δ Z,vector (magneticExtension (normalizedKernel Q)) Δ w⟫ =
      weight₀ Δ w * value (normalizedKernel Q) (monic w.label (inversion ∘ w.point) * Z) := by
  have hin : monic w.label w.point ∈ Clean (Inner 0 1) := clean_monic _ w.distinct fun k => ⟨w.nonzero k,by
    rw [sub_zero]
    exact w.inside k⟩
  rw [vector_eq_state,← state_monic s w.label w.good,real_inner_comm,inner_state s.geometry.conformal hin hZ,
    sphere_monic,smul_mul_assoc,map_smul,smul_eq_mul]
  rfl

/-- The word law of one table near the base point. -/
structure Obeys (s : System Q Δ) (T : Family (Primary (magneticExtension (normalizedKernel Q)) Δ 3))
    (W : Fin 3 → Fin 3 → Table) (w : Word) (Y : Table) (a : Fin 3 → Fin 3 → Point 2 × Point 2 → ℝ) : Prop where
  continuous : ∀ i j, ContinuousOn (a i j) (shell ×ˢ closedBall base reach)
  limit : ∀ i j, ∀ y ∈ shell, ∀ v ∈ closedBall base reach, Tendsto (fun e =>
    ⟪Table.state (normalizedKernel Q) Δ (place y (scaled Δ e (W i j)) * place v Y),
      vector (magneticExtension (normalizedKernel Q)) Δ w⟫) (𝓝[>] 0) (𝓝 (a i j (y,v)))
  move : ∀ v ∈ closedBall base reach, ∀ j, HasDerivAt (fun t : ℝ =>
    ⟪Table.state (normalizedKernel Q) Δ (place (v + t • axis j) Y),vector (magneticExtension (normalizedKernel Q)) Δ w⟫)
      (∫ y in shell, ∑ i, fderiv ℝ collar y (axis i) * a i j (y,v)) 0

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction
end
