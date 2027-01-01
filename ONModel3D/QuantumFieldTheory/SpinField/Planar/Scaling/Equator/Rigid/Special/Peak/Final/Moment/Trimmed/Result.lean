module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Trimmed.Choose
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.UnitPrice.Supply
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Simultaneous cutoff of the source and the moment window at
unit magnetic scale, with the full order chosen at each visit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Critical NonGaussian Real Set Stress.Fixed
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion (Frame)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Source.Lattice (Window)

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}

namespace Trimmed

variable {A B C K M Z W P R T d e η β α V Q : ℝ} {n k m N : ℕ}
    {G : Primitive.Control} {Y : Shell ν B G} {O : Set (FieldLaw 2)}

theorem setup (s : Scene hν hS hp) (Y : Shell ν B s.initial.g)
    (ha : 1 ≤ A) (h : UnitPrice.Equipped Y A) (hc : ChargedTail Y) :
    ∃ C ≥ (1:ℝ), ∃ e₀ > (0:ℝ), ∀ e ∈ Ioc (0:ℝ) e₀,
      ∀ m : ℕ, ∃ O : Set (FieldLaw 2), IsOpen O ∧ s.F ⊆ O ∧
        ∀ P ∈ Ioc (0:ℝ) e, ∀ D ≥ (1:ℝ), Actual Y S p O e P D C m := by
  obtain ⟨P,hP,α,hα,β,_,n,e₁,he₁,h⟩ := h
  obtain ⟨η,hη,T,hT,e₂,he₂,hc⟩ := charged hc
  obtain ⟨V,hV,hd⟩ := derivatives Y.small.1 hα n
  obtain ⟨Q,_,hq⟩ := signed
  refine ⟨scale P T n,scale_one hP T n,min e₁ e₂,lt_min he₁ he₂,?_⟩
  intro e he m
  obtain ⟨k,hk,hk'⟩ := choice Y.small.1 (lt_min hα hη) m
  obtain ⟨W,_,Z,hZ,O,ho,hf,N,hs⟩ := Shelter.exterior hν hS hp s.primary
    (quiet_family hν hS hp s.ready).2.1 (Chart.floor_pos ha) (order k m)
  refine ⟨O,ho,hf,?_⟩
  intro u hu D hD
  obtain ⟨he₁,he₂⟩ := le_min_iff.mp he.2
  obtain ⟨R,hR,hr⟩ := hc e ⟨he.1,he₂⟩ u hu D hD
  exact choose (h e ⟨he.1,he₁⟩ u hu D hD) hR hT hη hr hZ hs hk hk' hd hV hq

end Trimmed

theorem trim (s : Scene hν hS hp) : Compact s := by
  obtain ⟨A,hA,U,hU,h⟩ := UnitPrice.supply hν
  obtain ⟨V,_,hc⟩ := charged_tail hν
  refine ⟨max U V,hU.trans (le_max_left ..),?_⟩
  intro B hB
  obtain ⟨hu,hv⟩ := max_le_iff.mp hB
  obtain ⟨η,hη,he⟩ := h B hu
  refine ⟨η,hη,?_⟩
  intro Y hy
  obtain ⟨C,hC,e₀,he₀,ht⟩ := Trimmed.setup s Y hA (he Y hy)
    (hc hv Y (by linarith only [Y.reserve,Y.small.2]))
  refine ⟨C,hC,e₀,he₀,?_⟩
  intro e he m
  obtain ⟨O,ho,hf,h⟩ := ht e he m
  refine ⟨O,ho,hf,?_⟩
  intro P hP D hD
  obtain ⟨K,hK,N,hh⟩ := h P hP D hD
  refine ⟨K,hK,N,?_⟩
  intro F hF w M a q l d hn hd hP hw
  apply hh F hF w M a q l d hn hd _ hw
  subst ν
  exact hP

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
