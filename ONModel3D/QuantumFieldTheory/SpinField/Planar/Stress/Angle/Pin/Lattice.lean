module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Pin.Bond
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Pin.Limit
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.State

/-! Pin one of two disjoint nonnegative fields in a finite volume and retain
the resulting boundary source on the remaining lattice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Angle

open StatisticalMechanics StatisticalMechanics.PhaseDiagram NonGaussian
open StatisticalMechanics.FixedCenter (poleSpin)
open StatisticalMechanics.LayerBridge.Capacity (exchange)
open StatisticalMechanics.LeeYang (projection)
open StatisticalMechanics.Stiffness.Slab (pinned)

variable {D K : Finset Site}

namespace Pin

def partitionSites (h : K ⊆ D) : ↥K ⊕ ↥(D \ K) ≃ ↥D :=
  (Equiv.Finset.union K (D \ K) Finset.disjoint_sdiff).trans
    (Equiv.subtypeEquivRight fun _ => by rw [Finset.union_sdiff_of_subset h])

theorem exchange_pinned (h : K ⊆ D) (σ : ↥K → Spin 2) :
    exchange (start D) (stop D) (fun _ => betaChi) (pinned (partitionSites h) 0 σ) =
      exchange (start K) (stop K) (fun _ => betaChi) σ + projection (boundary D K) 0 σ +
        ∑ x ∈ D \ K, ∑ y ∈ D \ K, rate x y := by
  let η := fillRegion K (fun _ => poleSpin 0) σ
  have hK (x : ↥K) : η x.val = σ x := by simp [η, fillRegion, x.property]
  have hp (y : Site) (hy : y ∈ D \ K) : η y = poleSpin 0 := by
    simp [η, fillRegion, (Finset.mem_sdiff.mp hy).2]
  have hD : pinned (partitionSites h) 0 σ = fun x => η x.val := by
    funext x
    obtain ⟨k | p, rfl⟩ := (partitionSites h).surjective x
    · rw [pinned, joinSpins_left]
      exact (hK k).symm
    · rw [pinned, joinSpins_right]
      exact (hp p.val p.property).symm
  rw [hD, exchange_split h η hp, funext hK]

end Pin

/-- Pinning the part outside the surviving region bounds the original response
by that of the induced nearest-neighbour source against the remaining field. -/
theorem cross_le_pin (h : K ⊆ D) {a b : ↥D → ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hpa : ∀ x : ↥D, x.val ∈ K → a x = 0) (hpb : ∀ x : ↥D, x.val ∉ K → b x = 0) :
    latticeCross D a b ≤
      latticeCross K (boundary D K) (fun x => b ⟨x.val, h x.property⟩) :=
  Pin.cross_le_pinned (Pin.partitionSites h) (fun _ => NonGaussian.Threshold.betaChi_pos.le)
    ha hb (fun x => hpa _ x.property) (fun p => hpb _ (Finset.mem_sdiff.mp p.property).2)
    (Pin.exchange_pinned h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Angle
end
