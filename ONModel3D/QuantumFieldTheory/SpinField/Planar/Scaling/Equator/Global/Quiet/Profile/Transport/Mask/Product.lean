module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Charge.Translation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Pair.Join
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A paid reading may be multiplied by a single free-wall projection
on a disjoint guard. Use the paid representative chosen on the graph
with the projection core removed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Mask

open Critical NonGaussian Filter MeasureTheory StatisticalMechanics Real Set
open Stress.Fixed
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Selection.Speed (spacing)
open OrderedPhase.Wick (axisDerivative)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative tsupport_axisDerivative_subset)
open Insertion (Frame kernel kernel_smooth kernel_compact kernel_zero PositiveSource Pricing expense)
open scoped Topology ContDiff

variable {F : Frame} {ρ B C K : ℝ} {x y : Point 2} {i : Fin 3}
    {z : Site} {D : Finset Site}
open Selection.Observation.Estimate.Single (spin)
open Insertion (Rate rate)
open Equator.Window.Ramp.Budget.Plan.Scale (State leg leg_pos)
variable {ν : State} {u M : ℝ} {n : ℕ} {f : Point 2 → ℝ}

open Price (Paid)
open Frame (transferCost transferCost_pos)
open Selection.Observation.Estimate.Discrete (Raw vector tensor diff)
open Rigid.Special.Source.Flux (speed)
open Rigid.Special.Source.Insertion (point_bounded)

variable {P : Pricing F.ν B} {d r v L H b : ℝ} {U : Raw} {X : Observable}
    {c : Costs F.ν} {j : Fin 3}

variable {Y : Observable} {A : Site → ℝ}
open Price (Hole Packing Charged)
open Insertion (cut cut_one cut_zero CompactSource)
variable {p q : Hole} {w : Site} {I J : Finset Site}

theorem product (hc : Price.Rate C) (q : Hole) (hi : q.guard ⊆ I)
    (ha : 0 ≤ A) (hw : ∀ z ∈ q.guard, A z = 0)
    (hJ : J ⊆ I \ q.guard) (hx : Paid J A X M) :
    Paid I A (X*q.value) (C*q.charge*M) := by
  let b := fun _ : Unit => q
  let s : Finset Unit := {()}
  have hp : Packing I (I \ q.guard) b s :=
    ⟨Finset.sdiff_subset,fun _ _ => hi,
      fun _ _ => Finset.disjoint_left.mpr fun _ hx => (Finset.mem_sdiff.mp hx).2,
      fun _ _ _ _ e => (e (Subsingleton.elim ..)).elim⟩
  have hz : ∀ z ∈ I, z ∉ I \ q.guard → A z = 0 :=
    fun z hz hn => hw z (Classical.byContradiction fun ho => hn (Finset.mem_sdiff.mpr ⟨hz,ho⟩))
  have hj := hJ.trans Finset.sdiff_subset
  constructor
  intro Ω D hd hΩ
  have hD : Packing D (I \ q.guard) b s :=
    ⟨hp.inside.trans hd,fun i h => (hp.room i h).trans hd,hp.clear,hp.apart⟩
  obtain ⟨Y,hY,hy,hm,he⟩ := (hx.charge (hJ.trans hD.subset)
    (Finset.sdiff_subset.trans hΩ)).representative
  have hc' := hp.charge hc hd hΩ ha hz hY (hy.mono (Finset.coe_subset.mpr hJ))
  have eq : Price.bundle b s Y = Y * q.value := by
    funext σ
    simp [Price.bundle,b,s,mul_comm]
  rw [eq,show (∏ i ∈ s, C * (b i).charge) = C*q.charge by simp [s,b]] at hc'
  have h₁ := hc'.mono (mul_le_mul_of_nonneg_left hm (mul_nonneg hc.pos.le q.charge_nonneg))
  obtain ⟨Z,hZ,hz',h₀,h₂⟩ := h₁.representative
  refine ⟨hx.bounded.mul q.value_bounded,fun _ _ e => congrArg₂ (· * ·)
    (hx.support.mono (Finset.coe_subset.mpr hj) e)
    (q.value_support.mono (Finset.coe_subset.mpr hi) e),Z,hZ,hz',h₀,?_⟩
  intro W hW sw
  have hs : q.guard ⊆ Ω \ J := fun _ h => Finset.mem_sdiff.mpr
    ⟨hΩ (hd (hi h)),fun h' => (Finset.mem_sdiff.mp (hJ h')).2 h⟩
  have sy : DependsOn (q.value*W) (↑(Ω \ J) : Set Site) := fun _ _ e =>
    congrArg₂ (· * ·) (q.value_support.mono (Finset.coe_subset.mpr hs) e)
      (sw.mono (Finset.coe_subset.mpr (Finset.sdiff_subset_sdiff (Finset.Subset.refl _) hj)) e)
  rw [mul_assoc,he (q.value*W) (q.value_bounded.mul hW) sy,← mul_assoc,h₂ W hW sw]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Mask
end
