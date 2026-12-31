module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Trace.Scale.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Short.Counter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Reference.Increment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An arbitrarily small fixed comparison hole suffices for the
initial magnetic count. Enlarge it to a prescribed unit hole
without changing the order of the price. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame.Visit

open Critical Filter NonGaussian Real Set MeasureTheory Stress.Fixed
open Window.Ramp.Budget.Plan.Scale (State)
open Peak Peak.Curvature Peak.Wall
open Primitive (Control Family)
open Rigid.Special.Source (visit_primitive)
open Rigid.Special.Source.Lattice (Window)
open Rigid.Special.Source.Lattice renaming frame → sampled
open Rigid.Special.Source.Reference (outer Ward TraceBound)
open scoped Topology

variable {Y : ℝ → FieldLaw 2} {F O O' : Set (FieldLaw 2)} {m : FieldLaw 2 → ℝ}
    {b : ℝ → ℝ} {t₀ τ : ℝ} {E : Correction Y F O m b t₀} {z : ℕ → Sample}
    {ν : State} {V : ℝ → Fin 3 → Observable} {X : ℝ → ℝ → ℝ → Observable}
    {g : Control} {u : Ultrafilter ℕ} {h s d : ℝ}

open Rigid.Special.Source.Reference (traceAt traceAt_eq signed_bump test_bump bump_int)

theorem average_bound {G : Frame} {L H a : ℝ} (hs : |s| ≤ (1:ℝ))
    (ht : ∀ y, |y| ≤ 2 → |traceAt G L h y| ≤ H*a) :
    |G.traceAverage L h s| ≤ H*a := by
  have hb (v : ℝ) : ‖bump v * G.traceSum L h (G.tracePoint s v)‖ ≤ bump v * (H*a) := by
    rcases le_or_gt |v| 1 with hv | hv
    · have h₀ := ht (s-v) ((abs_sub ..).trans (by linarith only [hs,hv]))
      rw [traceAt_eq] at h₀
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (bump_nonneg _)]
      exact mul_le_mul_of_nonneg_left h₀ (bump_nonneg _)
    simp [bump_support hv]
  rw [traceAverage,abs_div,abs_of_pos (zero_lt_two : (0:ℝ) < 2)]
  refine (div_le_self (abs_nonneg _) one_le_two).trans ?_
  rw [← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le (bump_int.mul_const _) (.of_forall hb)).trans_eq
    (by rw [integral_mul_const,bump_integral,one_mul])

theorem small_coefficient {G : ℕ → Frame} {L a : ℕ → ℝ}
    (hw : Ward u G L a) (hb : TraceBound u G L a) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∃ C > (0:ℝ), ∀ᶠ i in u,
      ∀ s, |s| ≤ 1 → |(G i).coefficient h s| ≤ C * a i := by
  filter_upwards [hb 2,hw _ test_bump 1 one_pos 1 one_pos] with h ht hh
  obtain ⟨H,hH,he⟩ := ht
  refine ⟨1+H,by positivity,?_⟩
  filter_upwards [hh,he] with i hi hj s hs
  have ha := hi s hs
  rw [signed_bump] at ha
  exact (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans ha)).trans
    ((add_le_add le_rfl (average_bound hs hj)).trans_eq (by ring))

theorem unit_coefficient {w : ℕ → Rigid.Special.Source.Lattice.Window} {L a y r x : ℕ → ℝ} {P : ℝ} {T : Rate ν}
    (hw : Ward u (sampled ν V X z w) L a) (hb : TraceBound u (sampled ν V X z w) L a)
    (hy : Tendsto y u (𝓝[>] 0)) (hx : ∀ᶠ i in u, exp (-(x i)) ≤ a i)
    (hp : 0 ≤ P) (hr : ∀ᶠ i in u, r i ≤ 1)
    (hc : ∀ᶠ i in u, (sampled ν V X z w i).Chain T P (a i) (r i) (x i) (y i) 1) :
    ∃ C > (0:ℝ), ∀ᶠ i in u, ∀ s, |s| ≤ 1 → |(sampled ν V X z w i).coefficient 1 s| ≤ C*a i := by
  obtain ⟨b,⟨C,hC,ht⟩,hb₁,hb₂⟩ :=
    ((small_coefficient hw hb).and (Ioo_mem_nhdsGT one_pos)).exists
  have h₁ := T.E.positive
  have h₂ := Count.volumeCost_pos
  have h₃ : 0 ≤ T.trace P := by unfold Rate.trace; positivity
  have h₄ : 0 ≤ T.noise P := by unfold Rate.noise; positivity
  have h₅ := zero_le_one.trans (dyadicCost_ge (one_pos : (0:ℝ) < 1))
  refine ⟨(T.trace P + T.noise P)*dyadicCost 1*b^(-(1:ℝ)) + C,by positivity,?_⟩
  filter_upwards [hy.eventually (Ioo_mem_nhdsGT hb₁),hx,hr,hc,ht] with i hi hei hri hci hti s hs
  have ha := (hci.slice hi.2.le le_rfl).correction hb₁ hb₂.le le_rfl one_pos hri 0 (fun _ => s)
  have hu : |(sampled ν V X z w i).coefficient b s - (sampled ν V X z w i).coefficient 1 s| ≤
      (T.trace P * a i + T.noise P * exp (-(x i))) * dyadicCost 1 * b^(-(1:ℝ)) := by
    exact ha
  rw [abs_sub_comm] at hu
  refine (sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans hu)).trans ?_
  exact (add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hei h₄)) h₅)
    (by positivity : 0 ≤ b^(-(1:ℝ)))) (hti s hs)).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame.Visit
