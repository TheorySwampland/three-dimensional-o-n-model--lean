module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Surface.Net
public import UniqueCFT.Conformal.Modular.Inclusion.Kinematics
public import UniqueCFT.Entropy.Notch.Seam
public import UniqueCFT.Entropy.Planar.Development

/-! Open horizontal sections in a causal development agree with the original time-zero net. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Surface

open Set
open UniqueCFT.Geometry.Wedge
open UniqueCFT.Geometry.Pulse (plane time position develop plane_develop isOpen_develop)
open UniqueCFT.Entropy
open UniqueCFT.Entropy.PulseWord.Algebra (Apart)
open UniqueCFT.GNS.Spectrum.Completion (Generated)
open UniqueCFT.Modular.Table (translation)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {T : Translation H}
    {U V : Set Point} {A B : VonNeumannAlgebra H}

open UniqueCFT.Entropy.Pulse
open UniqueCFT.Modular.Inclusion
open UniqueCFT.Entropy.PulseWord.Algebra (Cyclic anti)

variable {N : Net H} {Ω : H} {D : Set ℂ}

def ground (h : Speed T M) (hM : Generated M)
    (hv : ∀ p, T.op p Ω = Ω)
    (hc : ∀ D, IsOpen D → D.Nonempty → Cyclic (M D) Ω) : Ground H where
  net := net T hM
  vacuum := Ω
  locality := h.locality hM
  cyclic U hu hne := by
    obtain ⟨p,hp⟩ := hne
    have hn : (sectionAt (time p) U).Nonempty :=
      ⟨position p,show slice (time p) (position p) ∈ U by rwa [slice_eq]⟩
    have hh : Cyclic (stage T M (time p) (sectionAt (time p) U)) Ω :=
      UniqueCFT.Modular.cyclic_conjugate (hc _ (section_open _ hu) hn)
        (U := translation T (slice (time p) 0)) (hv _) rfl
    exact hh.mono (stage_le T M (time p) U)

/-- Approximate duality on bounded regions suffices to recover every open time-zero algebra. -/
theorem plane_eq (hl : Local N.alg) (hc : Notch.Compatible M N)
    (ho : Notch.Outer M) (hd : IsOpen D) : planeNet N D = M D := by
  rw [planeNet_open N hd]
  refine le_antisymm ?_ (hc hd (isOpen_develop hd)
    (image_subset_iff.mpr (plane_develop D).ge))
  apply N.generate _ _ (isOpen_develop hd)
  intro p hp
  obtain ⟨A,ha,hA,hAD,hpA⟩ := interior_development hd isCompact_singleton
    (singleton_subset_iff.mpr hp)
  refine ⟨develop A,isOpen_develop ha,hpA (mem_singleton _),?_⟩
  have he := isClosed_closure (s := A) |>.isOpen_compl
  have hd' : D.Nonempty := ⟨_,hp (UniqueCFT.Geometry.Pulse.foot_mem p)⟩
  have hs : Disjoint (closure A)ᶜ A := disjoint_compl_left.mono_right subset_closure
  refine (hl _ _ (isOpen_develop he) (isOpen_develop ha)
    (fun _ hx _ hy => UniqueCFT.Geometry.Pulse.spacelike_develop hs hx hy)).trans ?_
  exact (anti (hc he (isOpen_develop he)
    (image_subset_iff.mpr (plane_develop _).ge))).trans
      (ho (hA.isBounded.subset subset_closure) hd hd' hAD)

theorem plane_compatible (hl : Local N.alg) (hc : Notch.Compatible M N)
    (ho : Notch.Outer M) : Notch.Compatible (planeNet N) N := by
  intro D U hd hu h
  rw [plane_eq hl hc ho hd]
  exact hc hd hu h

theorem plane_outer (hl : Local N.alg) (hc : Notch.Compatible M N)
    (ho : Notch.Outer M) : Notch.Outer (planeNet N) := by
  intro A B ha hb hn h
  rw [plane_eq hl hc ho hb,plane_eq hl hc ho isClosed_closure.isOpen_compl]
  exact ho ha hb hn h

end Surface

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
