module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet.Far.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet.Far.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Sheet.Count
import Mathlib.Tactic.Linarith

/-! In a finite thermal cube the conditional information between two
small cubes decreases as the inverse sixth power of their separation
in mass units. The constants are uniform in the temperature. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet.Far

open Filter MeasureTheory Finset StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (boxSum twoPoint)
open NonGaussian.Bridge (freeGraph response)
open NonGaussian.Bridge.Prediction (observedSites mem_observedSites through_add_real)
open Equator.Window Equator.Window.Bridge
open Equator.Window.Ramp (Panel Label truth sites)
open Equator.Prior.Sheet (Thin window window_core cube_mono)
open Detect (Row Coupling coupling_pos)
open Critical (pointDecayConstant pointDecayConstant_pos)

variable {β C D E γ N M H Q : ℝ} {μ : ProbabilityMeasure (SpinConfiguration 2)}
    {r n m : ℕ} {c d : Site} {Λ S U V : Finset Site} {L R : Panel}

open Detect.Window.Ramp.Shell (Origin)
open Equator.Prior.Sheet (Covered)
open Stress.Fixed.Construction.Displacement.Report

theorem estimate (htw : Current.BoundedTwist) (k : ℕ) (b : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (β : ℝ) (μ : ProbabilityMeasure (SpinConfiguration 2)) [Coupling β],
    Row β μ → ∀ {r n t : ℕ} {c d : Site} {U P J T : Finset Site},
    1 ≤ r → 2*r ≤ n → ((r:ℝ) * Thermal.m β ≤ 1 ∨ r = 1) →
    move c (box (20*r)) ⊆ box t → move d (box (20*r)) ⊆ box t →
    (∀ x ∈ move c (box (2*r)), ∀ y ∈ move d (box (2*r)), ((r+n:ℕ):ℝ) < dist x y) →
    window c r ⊆ U → window d r ⊆ U → neighborhood U ⊆ box t →
    J ⊆ U → Covered k b J → P ⊆ move c (box r) → T ⊆ move d (box r) →
      Equator.Prior.cmi (sample β t) J P T ≤ C / (1 + n * Thermal.m β)^6 := by
  classical
  obtain ⟨o⟩ := Origin.choose htw
  let q := 40000 * (|b|+1) * k
  have hq : 0 ≤ q := by unfold q; positivity
  obtain ⟨Z,hZ⟩ := eventually_atTop.mp (screens htw o hq)
  obtain ⟨C,hC,h⟩ := charge o hq Z
  refine ⟨C,hC,?_⟩
  intro β μ _ hμ r n t c d U P J T hr hn hm hl hu hsep h₁ h₂ hU hj ho hp ht
  have hβ := m_nonneg (Length.in_band hμ.band)
  obtain ⟨x,m,H,hz,hx,hh,s,hc⟩ := h ((n:ℝ)*Thermal.m β) (by positivity)
  let σ : SpinConfiguration 2 := XY.aligned
  have hw : LayerBridge.Surface.InRegion β U (volumeLaw β (box t) 0 σ) :=
    Detect.Window.Ramp.Budget.Density.in_region σ hU
  obtain ⟨L,hL,el⟩ := hZ x hz β μ hμ (S := J ∩ window c r) σ hr hm hl inter_subset_right (ho.mono inter_subset_left).thin
  obtain ⟨R,hR,er⟩ := hZ x hz β μ hμ (S := J ∩ window d r) σ hr hm hu inter_subset_right (ho.mono inter_subset_left).thin
  have hd : Disjoint (move c (box (2*r))) (move d (box (2*r))) := by
    refine disjoint_left.mpr fun z hz hu => ?_
    have hh := hsep z hz z hu
    rw [dist_self] at hh
    exact hh.not_ge (Nat.cast_nonneg _)
  have hxp : (2*x)^(32*o.d.p) ≤ (2*x)^(96*o.d.p) :=
    pow_le_pow_right₀ (by linarith) (by omega)
  have he := separated (o.calibration β μ hμ) s hr hn hm
    (Ramp.Panel.relax hL hxp) (Ramp.Panel.relax hR hxp)
    ((cube_mono (by omega)).trans hl) ((cube_mono (by omega)).trans hu)
    (fun i hi j hj => hsep i (hL.1 hi) j (hR.1 hj)) hh ho.thin
    (hj.trans ((subset_neighborhood _).trans hU)) σ
  rw [neg_mul] at he
  have hw₁ : P ⊆ U := hp.trans ((cube_mono (by omega)).trans (window_core.trans h₁))
  have hw₂ : T ⊆ U := ht.trans ((cube_mono (by omega)).trans (window_core.trans h₂))
  rw [local_cmi β hU (boxSum μ r) hj hw₁ hw₂]
  exact (read (X := boxSum μ r) hw hr hj h₁ h₂ hp ht hL.1 hR.1 hd).trans
    ((add_le_add (add_le_add el er) he).trans hc)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet.Far
end
