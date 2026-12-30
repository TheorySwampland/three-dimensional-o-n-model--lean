module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Context.Extend
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.View.Observer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Context.Straight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.View.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Context.Translate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.View.Cost
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Represent a small translation by the flux of the stress tensor against the observation. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction

section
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
    {W : Fin 3 → Fin 3 → Table} {κ M δ : ℝ}
    {Λ : Table →ₗ[ℝ] ℝ} {hν : IsFreeBoundaryState betaChi ν} {n : ℕ}

variable {w : Word} {Y Z : Table} {a b : Fin 3 → Fin 3 → Point 2 × Point 2 → ℝ}

theorem View.obeys (S : View hν F p s T W κ M δ R₀ Λ) (w : Word) {e : ℝ}
    (he : 0 < e) (he' : 2*e < small) (μ : Mark) : ∃ a, Obeys s T W w (seed Δ W e μ) a := by
  obtain ⟨_,_,h⟩ := seed_price S.raw S.probe S.cluster S.templates small_pos
  exact obeys_table S.templates S.stress w (h e he he' μ).1

end

section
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
    {W : Fin 3 → Fin 3 → Table} {κ M δ : ℝ}
    {Λ : Table →ₗ[ℝ] ℝ} {hν : IsFreeBoundaryState betaChi ν} {n : ℕ}

theorem View.reproduces_straight (S : View hν F p s T W κ M δ R₀ Λ) {e : ℝ} (he : 0 < e) (he' : 2*e < small)
    (μ : Mark) (j : Fin 3) {h : ℝ} (hh : |h| ≤ reach) :
    Reproduces Q Δ W (straight j h) (pull j h) (seed Δ W e μ) (increment j h (seed Δ W e μ)) := by
  intro w
  obtain ⟨a,ha⟩ := S.obeys w he he' μ
  exact ⟨fun i k q => a i k (q.2,straight j h q.1),fun i k q hq =>
    ha.limit i k _ hq.2 _ (mem_closedBall.mpr (straight_near j hh hq.1)),ha.interval j hh⟩

theorem View.increment_calm (S : View hν F p s T W κ M δ R₀ Λ) :
    ∃ A r : ℝ, 0 ≤ A ∧ 0 < r ∧ ∀ e, 0 < e → e ≤ r → ∀ μ : Mark, ∀ j h, |h| ≤ reach →
      Calm hν F p Q Δ A (increment j h (seed Δ W e μ)) := by
  obtain ⟨A,r,hA,hr,ha⟩ := single_calm_view S
  refine ⟨A+A,r,by positivity,hr,fun e he he' μ j h hh => ?_⟩
  have h₁ := straight_near j hh (t := 1) ⟨zero_le_one,le_rfl⟩
  rw [straight,one_mul] at h₁
  exact (ha e he he' μ _ h₁).sub (ha e he he' μ _ (by rw [dist_self]; exact reach_pos.le))

end

section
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
    {W : Fin 3 → Fin 3 → Table} {κ M δ : ℝ}
    {Λ : Table →ₗ[ℝ] ℝ} {hν : IsFreeBoundaryState betaChi ν} {n : ℕ}

variable {R d : ℝ} {z : Config 2 n} {x : Point 2}

theorem View.view_mark (S : View hν F p s T W κ M δ R₀ Λ) (h : Clearing R₀ x z R)
    (hd : 0 < d) (hd' : 2*d < R) (η : Fin n → Mark) (μ : Mark) {v : Point 2} (hv : dist v base ≤ reach) :
    Tendsto (fun a => view Λ Δ W η z x d a (stretch Δ d (place v (seed Δ W a μ)))) (𝓝[>] 0)
      (𝓝 (d^(markEnergy Δ μ)*lone Λ Δ W η z μ (frameMap x d v))) := by
  have hf := h.free (frameMap_close _ hd hd' (reach_near hv))
  have hl := (S.limit (Fin.cons μ η) hf).comp (fine_cons (scale_fine hd) fine_diagonal)
  refine (hl.const_mul _).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact (view_single η z x v hd ha μ).symm

theorem View.shift_bound (S : View hν F p s T W κ M δ R₀ Λ) (h : Clearing R₀ x z R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {d : ℝ}, 0 < d → 2*d < R → d ≤ 1 →
      ∀ (η : Fin n → Mark) (μ : Mark) (j : Fin 3) (u : ℝ), |u| ≤ reach →
        |lone Λ Δ W η z μ (x + (d*u) • axis j) - lone Λ Δ W η z μ x -
          effect Λ Δ W η z x d (straight j u) (pull j u) μ| ≤ C*d^3 := by
  obtain ⟨A,r,hA,hr,hc⟩ := S.increment_calm
  obtain ⟨B,hB,hg⟩ := straight_guided
  obtain ⟨C,hC,hb⟩ := S.defect_bound h hA hB
  refine ⟨C,hC,fun {d} hd hd' h₁ η μ j u hu => hb hd hd' h₁ (hg j u hu) η μ
    (D := fun e => increment j u (seed Δ W e μ)) ?_ ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT hr,Ioo_mem_nhdsGT (half_pos small_pos)] with e he he'
    exact ⟨hc _ he.1 he.2.le μ j u hu,S.reproduces_straight he.1 (by linarith only [he'.2]) μ j hu⟩
  · have hu' := straight_near j hu (t := 1) ⟨zero_le_one,le_rfl⟩
    rw [straight,one_mul] at hu'
    have h₂ := (S.view_mark h hd hd' η μ hu').sub (S.view_mark h hd hd' η μ
      (show dist base base ≤ reach by rw [dist_self]; exact reach_pos.le))
    rw [frameMap_step,frameMap_base,← mul_sub] at h₂
    simpa only [increment,map_sub] using h₂

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction
