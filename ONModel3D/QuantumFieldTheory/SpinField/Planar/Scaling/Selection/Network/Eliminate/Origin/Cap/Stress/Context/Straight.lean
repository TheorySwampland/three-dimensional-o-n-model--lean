module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Context.Reaction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Context.Extend
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The integrated Ward identity for a straight displacement of one mark.
The time parameter always runs from zero to one, also for negative shifts. -/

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

open Planar.Stress.Fixed (Observable)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {Δ R₀ : ℝ} {s : System Q Δ} {T : Family (Primary (magneticExtension (normalizedKernel Q)) Δ 3)}
    {W : Fin 3 → Fin 3 → Table} {κ M δ K : ℝ} {m : Mesh ν F p Q R₀} {X : ℕ → Observable} {U : Ultrafilter ℕ}
    {Λ : Table →ₗ[ℝ] ℝ} {hν : IsFreeBoundaryState betaChi ν} {n : ℕ}

/-- A straight path from the base to a nearby point. -/
def straight (j : Fin 3) (h t : ℝ) := base + (t*h) • axis j

/-- Cutoff gradient times the velocity of the path. -/
def pull (j : Fin 3) (h : ℝ) (q : Panel) (i k : Fin 3) : ℝ :=
  if k = j then h * fderiv ℝ collar q.2 (axis i) else 0

def increment (j : Fin 3) (h : ℝ) (Y : Table) : Table :=
  place (base + h • axis j) Y - place base Y

theorem straight_near (j : Fin 3) {h t : ℝ} (hh : |h| ≤ reach) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    dist (straight j h t) base ≤ reach := by
  rw [straight,dist_eq_norm,add_sub_cancel_left,norm_smul,axis,Pi.norm_single,norm_one,mul_one,
    Real.norm_eq_abs,abs_mul,abs_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans hh

theorem straight_guided : ∃ B : ℝ, 0 ≤ B ∧ ∀ j h, |h| ≤ reach → Guided (straight j h) (pull j h) B := by
  obtain ⟨B,hB⟩ := shell_compact.exists_bound_of_continuousOn
    ((show ContDiff ℝ ∞ ⇑collar from collar.contDiff).continuous_fderiv (by simp)).continuousOn
  have hr := reach_pos
  refine ⟨reach*|B|,by positivity,fun j h hh => ⟨by unfold straight; fun_prop,fun _ ht =>
    straight_near j hh ht,fun i k => ?_,fun q hq i k => ?_⟩⟩
  · by_cases h : k = j
    · simp only [pull,h,ite_true]
      exact (continuous_const.mul ((collar_continuous i).comp continuous_snd)).continuousOn
    · simp only [pull,h,ite_false]
      exact continuousOn_const
  · unfold pull
    split_ifs
    · rw [abs_mul]
      refine mul_le_mul hh ?_ (abs_nonneg _) hr.le
      have hu := (fderiv ℝ collar q.2).le_opNorm (axis i)
      rw [Real.norm_eq_abs,axis,Pi.norm_single,norm_one,mul_one] at hu
      exact hu.trans ((hB _ hq.2).trans (le_abs_self B))
    · rw [abs_zero]
      positivity

theorem pull_weigh (j : Fin 3) (h : ℝ) (a : Fin 3 → Fin 3 → Panel → ℝ) (q : Panel) :
    panelWork (pull j h) a q = h * ∑ i, fderiv ℝ collar q.2 (axis i) * a i j q := by
  simp [panelWork,pull,ite_mul,mul_assoc,Finset.mul_sum]

/-- The calculation of the shell integral against one exterior word. -/
theorem Obeys.interval {w : Word} {Y : Table} {a : Fin 3 → Fin 3 → Point 2 × Point 2 → ℝ}
    (ha : Obeys s T W w Y a) (j : Fin 3) {h : ℝ} (hh : |h| ≤ reach) :
    (∫ q in panel, panelWork (pull j h) (fun i k q => a i k (q.2,straight j h q.1)) q) =
      ⟪Table.state (normalizedKernel Q) Δ (increment j h Y),vector (magneticExtension (normalizedKernel Q)) Δ w⟫ := by
  let u := vector (magneticExtension (normalizedKernel Q)) Δ w
  let g (r : ℝ) := ⟪Table.state (normalizedKernel Q) Δ (place (straight j h r) Y),u⟫
  let b (i k : Fin 3) (q : Panel) := a i k (q.2,straight j h q.1)
  let f := panelWork (pull j h) b
  obtain ⟨_,_,hB⟩ := straight_guided
  have hc : ContinuousOn f panel := by
    refine (hB j h hh).weigh_continuous fun i k => ?_
    exact (ha.continuous i k).comp (f := fun q : Panel => (q.2,straight j h q.1))
      (continuous_snd.prodMk ((hB j h hh).path.comp continuous_fst)).continuousOn
      (fun q hq => ⟨hq.2,mem_closedBall.mpr (straight_near j hh hq.1)⟩)
  have hi : IntervalIntegrable (fun r => ∫ y in shell, f (r,y)) volume 0 1 := by
    have hi := hc.integrableOn_compact (μ := volume) panel_compact
    unfold IntegrableOn panel at hi
    rw [Measure.volume_eq_prod,← Measure.prod_restrict] at hi
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr hi.integral_prod_left
  have hd (r : ℝ) (hr : r ∈ Set.uIcc (0:ℝ) 1) : HasDerivAt g (∫ y in shell, f (r,y)) r := by
    rw [Set.uIcc_of_le zero_le_one] at hr
    have h₁ := ha.move _ (mem_closedBall.mpr (straight_near j hh hr)) j
    have h₂ := h₁.scomp_of_eq r (((hasDerivAt_id' r).sub_const r).mul_const h) (by simp)
    rw [one_mul,smul_eq_mul,← integral_const_mul] at h₂
    refine (h₂.congr_deriv (integral_congr_ae (.of_forall fun y => (pull_weigh j h b (r,y)).symm))).congr_of_eventuallyEq
      (.of_forall fun r' => ?_)
    have he : straight j h r' = straight j h r + ((r'-r)*h) • axis j := by
      rw [straight,straight,add_assoc,← add_smul,← add_mul,add_sub_cancel]
    exact congrArg (fun x => ⟪Table.state (normalizedKernel Q) Δ (place x Y),u⟫) he
  rw [panel_integral hc,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  simp [g,straight,u,increment,inner_sub_left]

/-- The full displacement is read by exterior words. -/
theorem Scene.reproduces_straight (S : Scene hν s T W κ M δ m X U K Λ) {e : ℝ} (he : 0 < e) (he' : 2*e < small)
    (μ : Mark) (j : Fin 3) {h : ℝ} (hh : |h| ≤ reach) :
    Reproduces Q Δ W (straight j h) (pull j h) (seed Δ W e μ) (increment j h (seed Δ W e μ)) := by
  intro w
  obtain ⟨a,ha⟩ := S.obeys w he he' μ
  exact ⟨fun i k q => a i k (q.2,straight j h q.1),fun i k q hq =>
    ha.limit i k _ hq.2 _ (mem_closedBall.mpr (straight_near j hh hq.1)),ha.interval j hh⟩

theorem Scene.increment_calm (S : Scene hν s T W κ M δ m X U K Λ) :
    ∃ A r : ℝ, 0 ≤ A ∧ 0 < r ∧ ∀ e, 0 < e → e ≤ r → ∀ μ : Mark, ∀ j h, |h| ≤ reach →
      Calm hν F p Q Δ A (increment j h (seed Δ W e μ)) := by
  obtain ⟨A,r,hA,hr,ha⟩ := single_calm S
  refine ⟨A+A,r,by positivity,hr,fun e he he' μ j h hh => ?_⟩
  have h₁ := straight_near j hh (t := 1) ⟨zero_le_one,le_rfl⟩
  rw [straight,one_mul] at h₁
  exact (ha e he he' μ _ h₁).sub (ha e he he' μ _ (by rw [dist_self]; exact reach_pos.le))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction
end
