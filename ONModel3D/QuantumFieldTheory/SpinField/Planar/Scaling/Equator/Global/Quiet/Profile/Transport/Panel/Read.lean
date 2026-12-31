module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Panel.Erase
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Change.Rigid.Power
import Mathlib.Tactic.Positivity

/-! A marked detector panel tested on a wall. The geometric
velocity, report plan, and wall are the same in the chain and
endpoint estimates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport

open Critical NonGaussian MeasureTheory StatisticalMechanics
open Stress.Fixed Stress.Fixed.Construction Posterior Mesh
open Mesh.Height
open Chain.Detector (joint)
open Response.Probe (Sample Bounds normal)
open Equator.Trace.Source.Local.Report (mark mark_square markCost noise_eq noiseCost)
open Selection.Observation.Estimate.Ward
open scoped Classical

variable {I : Type} [Fintype I] {ν : Grid.Law} {r : ℕ} {X : Observable}
    {T : Grid.Table I} {A : Finset Site} {L h a B : ℝ}
    {V : I → Chain.Label → Fin 2 → Observable} {n : ℕ}

open QFTInfra.Foundation
open Detector (picked position factor)
open Equator.Trace.Source.Local
open Chain (MeanAbs)
open Selection.Observation.Estimate.Discrete.Common
open Selection.Observation.Estimate.Discrete.Change

variable {U : Set (Point 2)} {K M D E w R : ℝ} {s : Spacing} {Z : Stokes.Potential}

open Report (Plan kept average magnetic)

def reportCost (a B K R D h E : ℝ) (n N : ℕ) :=
  Rigid.constant a B n * K * R^6 * D^8 * h⁻¹^3 *
    (Real.sqrt (Real.sqrt E) + Real.exp (-((N:ℝ)^2)/4))

theorem read (hν : IsFreeBoundaryState betaChi ν) {N : ℕ} {e : Fin n ↪ I × Fin 2}
    {c F : ℝ} (ht : Rigid.Design T ν s U e h a B c D R w E (Report.motionPrice a B c n N))
    (hx : WallTest r X) (hL : 0 < L) (hF : 0 ≤ F) (hK : 0 < K)
    (hc : |c| ≤ Rigid.centerCost a B n)
    (hA : ∀ i j k, k ≤ 4 → ∀ x, ‖iteratedFDeriv ℝ k (Z i j) x‖ ≤ K)
    (hm : ∀ i, T.pos i ∉ U → Stokes.motion Z (T.pos i) = 0)
    (hh : ∀ i j, T.pos i ∉ U → T.pos j ∉ U → Stokes.cutLine Z (T.pos i) (T.pos j) = 0)
    (he : ∀ i, T.pos i ∈ U →
      Endpoint.tv ν T.signal (Response.Support.inner s (T.pos i) w) (cubeWall r) ≤ F)
    (P : Plan T (Stokes.motion Z) (Stokes.cutLine Z) w) (hp : ∀ i, Rigid.Paid ν s h E (P i))
    (hd : ∀ i, (P i).Clear e) :
    Integrable (fun σ => Report.average ν P σ * (X σ * (Report.magnetic T e σ - c))) ν.toMeasure ∧
    |(∑ k, ∫ σ, picked T (Stokes.motion Z) e k σ * X σ ∂ν.toMeasure) -
      ∫ σ, Report.average ν P σ * (X σ * (Report.magnetic T e σ - c)) ∂ν.toMeasure| ≤
        216*K*D*h⁻¹*(L*F+readCost a B c n/L) + reportCost a B K R D h E n N := by
  have hg : 0 ≤ Report.motionPrice a B c n N := by unfold Report.motionPrice; positivity
  obtain ⟨hl,hk⟩ := Rigid.stokes_bound ht.radius hK hA
  obtain ⟨j,k,E₀,hr,hb⟩ := ht.totalPrice hg (by positivity : 0 ≤ 18*K)
    (by positivity : 0 ≤ 6*K) (Stokes.cutLine_swap Z) hm hh hl (fun _ _ => hk _ _) P hp
  have hu := Report.position_bound P ht.bounds ht.spacing ht.rate ht.envelope
    (Stokes.cutLine_swap Z) e c j k hr
  have h₁ := erase (Report.finite ht.bounds ht.spacing ht.rate ht.envelope) P e hd c hx hu
  exact ⟨h₁.1,(abs_sub_le _ _ _).trans (add_le_add
    (position_gap hν ht.bounds ht.inside ht.spacing ht.small ht.rate ht.envelope ht.short
      hx hL hF hK hA hm he ((Grid.card_le_dimension I).trans ht.dimension) e c)
    (h₁.2.trans (hb.trans (Rigid.budget_le ht.spacing ht.small ht.size ht.radius hK.le hc))))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport
end
