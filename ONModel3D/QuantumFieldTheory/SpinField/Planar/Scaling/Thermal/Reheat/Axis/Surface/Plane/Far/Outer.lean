module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Far.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Duality.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Matrix.Decay.Remote
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Surface.Outer

/-! Vanishing distant information turns the thermal exterior
test into the outer regularity needed for spacetime gluing. -/


@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Far

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Length (Band)
open scoped Topology InnerProductSpace


variable {χ : ℕ → Band}

open Metric Set Real Ultra Recover
open UniqueCFT.Entropy
open UniqueCFT.Entropy.PulseWord.Algebra (Cyclic anti)
open Lower.Surface (fixed_test fit shell bits_shell outer_shell collar)
open Surface.Plane.Duality (ExteriorTest)

variable {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter Index}
    {hV : (V : Filter Index) ≤ Light.mesh U} {ht : Tendsto t U atTop}
    {C D : Set ℂ} (hz : Tendsto (fun i => exp (t i) * Thermal.m (χ i)) U (𝓝 0))

include hz

theorem exterior (hgen : Generation t (realize χ hV ht)) (hl : ExteriorTest χ hV ht)
    (hc : Cyclic (localNet χ hV ht C) (origin χ hV ht))
    (hC : IsOpen C) (hwC : Sweep.Window C) (hd : IsOpen D) (hwD : Sweep.Window D)
    (hCD : closure C ⊆ D) {Y : operators Light.Wave.Layer}
    (hY : Remote V (Lower.Contact.test t (fun _ => (1,0)) D) Y) :
    observe χ hV ht Y ∈ localNet χ hV ht (closure C)ᶜ := by
  let P := Lower.Contact.test t (fun _ => (1,0)) D
  have hP : ∀ᶠ p : Index in V, P p.1 p.2.1 ⊆ Equator.Plane.layer p.2.1 := fit hV D
  have hf : ∀ᶠ p in V, P.bits p ⊆ Light.Patch.total p :=
    hP.mono fun _ hp => Equator.Plane.block_mono le_rfl hp
  have hsub : ∀ᶠ p : Index in V, Lower.Contact.test t (fun _ => (1,0)) C p.1 p.2.1 ⊆
      P p.1 p.2.1 := .of_forall fun p _ hx =>
    (fixed_test hwD _ _ _).mpr (hCD (subset_closure ((fixed_test hwC _ _ _).mp hx)))
  have hloc := hl.localized hC hwC hf hsub
  rw [← realize_observe]
  refine remote_mem χ hV hP (realize_origin χ hV ht) hc
    (hl.apart hC (disjoint_compl_left.mono_right subset_closure)) hloc ?_ hY
  intro η hη
  obtain ⟨R,_,hcost⟩ := Decay.remote_cost hz hV ht hwD 0 hη
  let Q := Light.Recover.outside (Lower.Contact.test t (fun _ => (1,0)) (ball (0:ℂ) R))
  refine ⟨Q,shell P Q,hcost.mono (fun _ h => ⟨Finset.sdiff_subset,h⟩),
    bits_shell _ _,fun Z hZ => ?_⟩
  rw [realize_observe]
  exact generated_observe χ hV ht hgen isClosed_closure.isOpen_compl (outer_shell hd hwD hCD R) hZ

theorem outer (hgen : Generation t (realize χ hV ht)) (hl : ExteriorTest χ hV ht)
    (hcy : ∀ D, IsOpen D → D.Nonempty → Cyclic (localNet χ hV ht D) (origin χ hV ht)) :
    Notch.Outer (localNet χ hV ht) := by
  intro A B ha hb hn hi
  obtain ⟨C,D,hc,hC,hne,hAC,hd,hD,hCD,hDB⟩ := collar ha hb hn hi
  let P := Lower.Contact.test t (fun _ => (1,0)) D
  have hP : ∀ᶠ p : Index in V, P p.1 p.2.1 ⊆ Equator.Plane.layer p.2.1 := fit hV D
  have hf : ∀ᶠ p in V, P.bits p ⊆ Light.Patch.total p :=
    hP.mono fun _ hp => Equator.Plane.block_mono le_rfl hp
  apply (anti (localNet_mono χ hV ht
    (compl_subset_compl.mpr (hAC.trans subset_closure)))).trans
  apply Lower.Contact.localized_le (W := realize χ hV ht) hV hf
  · intro Y hY
    rw [VonNeumannAlgebra.commutant_commutant,realize_observe]
    exact exterior hz hgen hl (hcy C hc hne) hc hC hd hD hCD hY
  intro X hX
  rw [realize_observe]
  exact generated_observe χ hV ht hgen hb ⟨closure D,hD.bounded.isCompact_closure,hDB,.of_forall fun _ _ hx =>
    subset_closure ((fixed_test hD _ _ _).mp hx)⟩ hX

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Far
end
