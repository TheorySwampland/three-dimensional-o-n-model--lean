module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Surface.Generation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Surface.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Far.Separation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Fitted.Inclusion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Surface.Collar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Surface.Remote
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Far.Tail
public import UniqueCFT.Entropy.Notch.Seam
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Limit.Frozen

/-! Duality with a positive collar on the physical plane, including the whole quantum exterior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Surface

open Set Filter Real MeasureTheory StatisticalMechanics
open UniqueCFT.Entropy
open Light (Index Patch)
open Light.Plane (Hilbert origin localNet realize observe Tested InRect rectangle samplePoint)
open NonGaussian (betaChi)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter Index}
  (hν : IsFreeBoundaryState betaChi ν)
  (hV : (V : Filter Index) ≤ Light.mesh U) (ht : Tendsto t U atTop)

open Metric Light.Ultra Light.Recover
open UniqueCFT.Entropy.PulseWord.Algebra (Cyclic anti)
open Sweep (Window)

include hV in
theorem fit (D : Set ℂ) :
    ∀ᶠ p : Index in V,
      Contact.test t (fun _ => (1,0)) D p.1 p.2.1 ⊆ Plane.layer p.2.1 := by
  refine (Light.eventually_mesh.mpr (.of_forall fun i => ?_)).filter_mono hV
  filter_upwards [Plane.Limit.eventually_layer (Contact.test t (fun _ => (1,0)) D i 0)]
    with n hn
  exact .of_forall fun _ => hn

variable {hν hV ht} {C D : Set ℂ}

theorem exterior (hgen : Generation hν hV ht) (hl : ExteriorTest hν hV ht)
    (hc : Cyclic (localNet hν hV ht C) (origin hν hV ht))
    (hC : IsOpen C) (hwC : Sweep.Window C) (hd : IsOpen D) (hwD : Sweep.Window D)
    (hCD : closure C ⊆ D) {Y : operators Light.Wave.Layer}
    (hY : Remote V (Contact.test t (fun _ => (1,0)) D) Y) :
    observe hν hV ht Y ∈ localNet hν hV ht (closure C)ᶜ := by
  let P := Contact.test t (fun _ => (1,0)) D
  have hP : ∀ᶠ p : Index in V, P p.1 p.2.1 ⊆ Plane.layer p.2.1 := fit hV D
  have hf : ∀ᶠ p in V, P.bits p ⊆ Patch.total p :=
    hP.mono fun _ hp => Plane.block_mono le_rfl hp
  have hsub : ∀ᶠ p : Index in V, Contact.test t (fun _ => (1,0)) C p.1 p.2.1 ⊆
      P p.1 p.2.1 := .of_forall fun p _ hx =>
    (fixed_test hwD _ _ _).mpr (hCD (subset_closure ((fixed_test hwC _ _ _).mp hx)))
  have hloc := hl.localized hC hwC hf hsub
  rw [← Light.Plane.realize_observe]
  refine Far.remote_mem hV hP (Light.Plane.realize_origin hν hV ht) hc
    (hl.apart hC (disjoint_compl_left.mono_right subset_closure)) hloc ?_ hY
  intro η hη
  obtain ⟨R,_,hcost⟩ := remote_cost hν hV ht hwD 0 hη
  let Q := outside (Contact.test t (fun _ => (1,0)) (ball (0:ℂ) R))
  refine ⟨Q,shell P Q,hcost.mono (fun _ h => ⟨Finset.sdiff_subset,h⟩),
    bits_shell _ _,fun Z hZ => ?_⟩
  rw [Light.Plane.realize_observe]
  exact hgen.mem isClosed_closure.isOpen_compl (outer_shell hd hwD hCD R) hZ

theorem outer (hgen : Generation hν hV ht) (hl : ExteriorTest hν hV ht)
    (hcy : ∀ D, IsOpen D → D.Nonempty → Cyclic (localNet hν hV ht D) (origin hν hV ht)) :
    Notch.Outer (localNet hν hV ht) := by
  intro A B ha hb hn hi
  obtain ⟨C,D,hc,hC,hne,hAC,hd,hD,hCD,hDB⟩ := collar ha hb hn hi
  let P := Contact.test t (fun _ => (1,0)) D
  have hP : ∀ᶠ p : Index in V, P p.1 p.2.1 ⊆ Plane.layer p.2.1 := fit hV D
  have hf : ∀ᶠ p in V, P.bits p ⊆ Patch.total p :=
    hP.mono fun _ hp => Plane.block_mono le_rfl hp
  apply (anti (Light.Plane.localNet_mono hν hV ht
    (compl_subset_compl.mpr (hAC.trans subset_closure)))).trans
  apply Contact.localized_le (W := realize hν hV ht) hV hf
  · intro Y hY
    rw [VonNeumannAlgebra.commutant_commutant,Light.Plane.realize_observe]
    exact exterior hgen hl (hcy C hc hne) hc hC hd hD hCD hY
  intro X hX
  rw [Light.Plane.realize_observe]
  exact hgen.mem hb ⟨closure D,hD.bounded.isCompact_closure,hDB,.of_forall fun _ _ hx =>
    subset_closure ((fixed_test hD _ _ _).mp hx)⟩ hX

end Surface

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
