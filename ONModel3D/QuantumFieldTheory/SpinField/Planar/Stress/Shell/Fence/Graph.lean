module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Fence.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Delete.Read

/-!
# An extension through a free outer cap

All interior bonds remain. Every additional bond touching the volume
is attached to the distinguished cap. A second interior interface can
therefore be used without changing the law on its inner side.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell

open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open LayerBridge.Twist Filter
open MeasureTheory hiding average
open scoped Topology

namespace Fence

open Joint

open Critical NonGaussian Construction Construction.WallGate
open XY.Current (internalBonds mem_internal internal_mono)

variable {Ω A B S T : Finset Site} {D E : Finset LatticeBond}
    {β C : ℝ} {o : ↥Ω}

/-- The graph D extends a free volume B solely through its cap T. -/
structure Extension (Ω B T : Finset Site) (D : Finset LatticeBond) : Prop where
  volume : B ⊆ Ω
  cap : T ⊆ B
  graph : D ⊆ internalBonds Ω
  free : internalBonds B ⊆ D
  contact : ∀ e ∈ D, e.1 ∈ B \ T ∨ target e ∈ B \ T → e ∈ internalBonds B

namespace Extension

variable (h : Extension Ω B T D) (o : ↥Ω)

include h

theorem extra (e : ↥(incidentBonds Ω))
    (he : first o e ∈ region Ω (B \ T) ∨ last o e ∈ region Ω (B \ T)) :
    XY.freeCoupling β B Ω e = Tube.coupling β Ω D e := by
  rw [← Tube.coupling_internal]
  by_cases hd : e.val ∈ D
  · have hm := mem_internal.mp (h.graph hd)
    simp only [first, last, index, mem_region, dite_eq_left hm.1, dite_eq_left hm.2] at he
    simp only [Tube.coupling, ite_eq_left hd, ite_eq_left (h.contact _ hd he)]
  · simp only [Tube.coupling, ite_eq_right hd, ite_eq_right (mt (@h.free _) hd)]

theorem separates (hβ : 0 ≤ β) (hs : S ⊆ B \ T) :
    Separates (first o) (last o) (Tube.coupling β Ω D) (XY.freeCoupling β B Ω)
      (region Ω S) (region Ω (B \ T)) (region Ω T) := by
  refine ⟨region_mono hs, region_disjoint Finset.sdiff_disjoint, XY.freeCoupling_nonneg hβ B Ω,
    ?_, ?_, h.extra o⟩
  · rw [← Tube.coupling_internal]
    exact Tube.coupling_mono hβ h.free
  · intro e he
    have heq : B \ T ∪ T = B := by
      ext x
      simp only [Finset.mem_union, Finset.mem_sdiff]
      have ht : x ∈ T → x ∈ B := fun h' => h.cap h'
      tauto
    rw [← region_union, heq]
    exact endpoints h.volume he o

theorem agrees (hA : A ⊆ B \ T) (hd : Disjoint A S)
    (ha : neighborhood A ∩ B ⊆ A ∪ S) :
    Agree (first o) (last o) (Tube.coupling β Ω D) (XY.freeCoupling β B Ω)
      (region Ω A) (region Ω S) := by
  have heq (e) (he : first o e ∈ region Ω A ∨ last o e ∈ region Ω A) :
      Tube.coupling β Ω D e = XY.freeCoupling β B Ω e :=
    (h.extra o _ (he.imp (fun h' => region_mono hA h') (fun h' => region_mono hA h'))).symm
  refine ⟨region_disjoint hd, heq, fun e he hn => ?_⟩
  rw [heq e he] at hn
  have hm : e.val.1 ∈ B ∧ target e.val ∈ B := by_contra fun h' => hn (ite_eq_right h')
  rw [← region_union]
  simp only [first, last, index, mem_region, dite_eq_left (h.volume hm.1),
    dite_eq_left (h.volume hm.2)] at he ⊢
  have hm' := endpoints_mem (mem_incident.mpr he)
  exact ⟨ha (Finset.mem_inter.mpr ⟨hm'.1, hm.1⟩), ha (Finset.mem_inter.mpr ⟨hm'.2, hm.2⟩)⟩

end Extension

end Fence

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Shell
end
