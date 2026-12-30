module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Biarc.Chamber
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Biarc.Move
public import UniqueCFT.Entropy.Contact.Motion

/-! The information gained in a central strip against the full exterior.
The cost is independent of the position of the frame in the chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Biarc.Frame

open Set
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Geometry.Wedge (conjugate conjugate_commutant)
open scoped RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

def fee (f : Frame) (x : H) (M : Set ℂ → VonNeumannAlgebra H) (p : ℝ × ℝ) (w b : ℝ) :=
  chargeAt x (M (f.lower p w b)) (M (f.upper p w b)) (M (f.disk (2*w))).commutant

namespace Move

variable {G : Ground H} {ξ : ℝ → H} {x : H} {f g : Frame} {A B : Set ℂ} {w : ℝ}

local notation "𝓜" => planeNet G.net

theorem region (m : Move G ξ f g) (ho : IsOpen A) (ha : A ⊆ f.disk (1/100))
    (hb : B ⊆ g.disk (1/100)) (hi : ∀ z ∈ f.disk (1/100), z ∈ A ↔ m.send z ∈ B) :
    conjugate m.unitary (𝓜 A) = 𝓜 B := by
  rw [m.image ho ha]
  apply congrArg 𝓜
  refine Subset.antisymm (image_subset_iff.mpr fun z hz => (hi _ (ha hz)).mp hz) ?_
  intro z hz
  have he := m.right (hb hz)
  exact ⟨m.back z,(hi _ (m.returns (hb hz))).mpr (he.symm ▸ hz),he⟩

theorem fee (m : Move G ξ f g) (hx : ‖x‖ = 1) (he : m.unitary x = x)
    (hw : 2*w ≤ 1/100) (p : ℝ × ℝ) (b : ℝ) :
    f.fee x 𝓜 p w b = g.fee x 𝓜 p w b := by
  have hi (k : Frame) : k.disk (2*w) ⊆ k.disk (1/100) :=
    fun _ h => lt_of_lt_of_le h hw
  have hd := m.region (f.disk_open _) (hi f) (hi g) fun z hz => by
    simp only [disk,mem_ofPred_eq,m.distance hz]
  have hl := m.region (f.lower_open p w b)
    (fun _ h => hi f h.1.1) (B := g.lower p w b) (fun _ h => hi g h.1.1) fun z hz => by
    simp only [lower,cut,disk,outside,panel,mem_inter_iff,mem_union,mem_preimage,
      mem_ofPred_eq,m.distance hz,m.score hz,m.tangent z hz]
  have hu := m.region (f.upper_open p w b)
    (fun _ h => hi f h.1) (B := g.upper p w b) (fun _ h => hi g h.1) fun z hz => by
    simp only [upper,cut,disk,panel,mem_inter_iff,mem_union,mem_preimage,mem_ofPred_eq,
      m.distance hz,m.score hz,m.tangent z hz]
  rw [Frame.fee,Frame.fee,← chargeAt_conjugate m.unitary hx,← conjugate_commutant,
    he,hl,hu,hd]

end Move
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Biarc.Frame
end
