module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Hinge.Plate

/-! The full increment needed in the central motion is the charge
of the region that changes from the first to the last cap. Its
partner is disjoint from the entire last cap. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Hinge

open Set
open Strong.Opening
open Refined.Cell (Seam)
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Isolated (planeNet_openLimit)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open scoped ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {x : H} {G : Ground H} {D P F Y A B U X R : Set ℂ}

local notation "𝓜" => planeNet G.net

variable {E : ℝ → Set ℂ} {C : ℝ}

structure Family (M : Set ℂ → VonNeumannAlgebra H) (E : ℝ → Set ℂ) (U : Set ℂ) : Prop where
  opened : ∀ u ∈ Icc (-12:ℝ) 12, IsOpen (E u)
  rim : ∀ u ∈ Icc (-12:ℝ) 12, Seam M (frontier (E u))
  last : E 12 ⊆ U
  covers : ∀ u ∈ Icc (-12:ℝ) 12, E u ⊆ E (-12) ∪ E 12
  mono : MonotoneOn (fun u => E u ∩ E 12) (Icc (-12:ℝ) 12)

def wall (E : ℝ → Set ℂ) := E 12 \ closure (E (-12))

namespace Family

variable (h : Family (planeNet G.net) E U)
include h

theorem open_wall : IsOpen (wall E) :=
  (h.opened _ ⟨by norm_num,le_rfl⟩).sdiff isClosed_closure

theorem open_reserve : IsOpen (reserveSet E U A B) :=
  (exterior_open _).union
    ((((h.opened _ ⟨le_rfl,by norm_num⟩).sdiff isClosed_closure).inter
      (exterior_open _)).inter (exterior_open _))

theorem reserve_disjoint : Disjoint (E 12) (reserveSet E U A B) := by
  refine Set.disjoint_left.mpr ?_
  rintro z hz (he|he)
  · exact he (subset_closure (h.last hz))
  exact he.1.1.2 (subset_closure hz)

theorem upper (m : Seamless 𝓜) :
    given 𝓜 E 12 ≤ join (given 𝓜 E (-12)) (𝓜 (wall E)) := by
  have hu := divide m (h.opened 12 ⟨by norm_num,le_rfl⟩)
    (h.opened (-12) ⟨le_rfl,by norm_num⟩) (h.rim _ ⟨le_rfl,by norm_num⟩)
  rw [inter_comm (E 12)] at hu
  exact (m.planar.isotone inter_subset_left).trans hu

theorem increasing [TopologicalSpace.SeparableSpace H]
    (m : Seamless 𝓜) (v : Vacuum x) (hc : 0 ≤ C)
    (hs : chargeAt x (given 𝓜 E (-12))
      (join (given 𝓜 E (-12)) (𝓜 (reserveSet E U A B))) (𝓜 (wall E)) ≤ ENNReal.ofReal C) :
    Increasing x (given 𝓜 E) (𝓜 (reserveSet E U A B)) C := by
  have hm := m.planar
  have hz := hm.locality (h.reserve_disjoint (A := A) (B := B))
  have ht := open_matrix hm (planeNet_openLimit G.net) (h.open_reserve (A := A) (B := B))
  have hr := open_matrix hm (planeNet_openLimit G.net) h.open_wall
  have hx : Apart (given 𝓜 E (-12)) (𝓜 (reserveSet E U A B)) :=
    hz.mono (hm.isotone inter_subset_right) le_rfl
  have hy : Apart (𝓜 (wall E)) (𝓜 (reserveSet E U A B)) :=
    hz.mono (hm.isotone sdiff_subset) le_rfl
  have hd : Apart (given 𝓜 E (-12)) (𝓜 (wall E)) :=
    hm.locality (Set.disjoint_left.mpr fun _ h₁ h₂ => h₂.2 (subset_closure h₁.1))
  rw [Strong.Opening.flip v ht hr hx.symm hy.symm hd] at hs
  refine ⟨hc,ht,?_,hz.mono (hm.isotone inter_subset_left) le_rfl,?_⟩
  · exact fun _ hi _ hj hij => hm.isotone (h.mono hi hj hij)
  exact (chargeAt_le_of_interval v.unit le_rfl (h.upper m) hx (hx.join_left hy)).trans hs

end Family

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong.Hinge
end
