module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Partition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step
import Mathlib.Tactic.Linarith

/-! # Reduction to four compact graph bands at a fixed dyadic scale

Only the graph between the two smooth margins can jump. The
reduction uses lattice submodularity and the exterior bound before
the microscopic tail is summed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step

open MeasureTheory Set Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

variable {S : Finset Sweep.Site → ℝ} {b r v w l ε : ℝ} {z : ℂ}

open Buffer

variable {d : Side} {p : Pole} {C u L : ℝ}

theorem patch_le (hs : Submodular S) (he : ExteriorMonotone S)
    (d : Side) (p : Pole) (hr : 0 < r) (hl : 0 < l) (hu : l ≤ 1/4) :
    half S d p r l ≤ (patch d p r l).reading S := by
  have hm := measurable_patch d p r l
  refine compare hs he (window_piece ..) (Frame.window_band _ hm) (window_base ..)
    (window_opposite ..) (Frame.window_lower _ hm) (Frame.window_upper _ hm)
    ((apart d hr hl).mono_left (inter_subset_left.trans sdiff_subset))
    ((apart_opposite d r l).mono_left inter_subset_left) (away d hr hl)
    (disjoint_left.mpr fun _ h h' => h'.2 h)
    (disjoint_left.mpr fun _ h h' => h'.2 h) (piece_subset d p hr hl hu) ?_ ?_ ?_
  · intro z hz
    rcases lt_or_ge (rise p z) (arc r l (along d z)) with h|h
    · exact Or.inl (below hr hl hu hz.1 h)
    exact Or.inr (above hr hu hz.1 h)
  · intro z hz
    have hx := hz.1.2
    change (patch d p r l).y z < (patch d p r l).graph ((patch d p r l).x z) at hx
    rw [height] at hx
    change rise p z - r < arc r l (along d z) - r at hx
    exact (below hr hl hu hz.1.1 (by linarith only [hx])).resolve_left
      (fun h => hz.2 (piece_subset d p hr hl hu h))
  intro z hz
  have hx := hz.1.2
  change (patch d p r l).graph ((patch d p r l).x z) ≤ (patch d p r l).y z at hx
  rw [height] at hx
  change arc r l (along d z) - r ≤ rise p z - r at hx
  exact above hr hu hz.1.1 (by linarith only [hx])

theorem tips_of_patch (hs : Submodular S) (he : ExteriorMonotone S) (hb : SiteBound S b)
    (hC : 0 < C) (hu : 0 < u)
    (h : ∀ (d : Side) (p : Pole), ∀ r > (0:ℝ), ∀ a ∈ Ioc (0:ℝ) u,
      L ≤ a*r → (patch d p r a).reading S ≤ C*a) : Buffer.Tips S := by
  refine tips_of_width hs hb (D := L) (C := 4*C) (by positivity)
    (lt_min hu (by norm_num : (0:ℝ) < 1/4)) ?_
  rintro r hr l ⟨hl,hl'⟩ hL
  obtain ⟨hu',ht⟩ := le_min_iff.mp hl'
  have h₁ (d : Side) (p : Pole) : half S d p r l ≤ C*l :=
    (patch_le hs he d p hr hl ht).trans (h d p r hr l ⟨hl,hu'⟩ hL)
  have h₂ (d : Side) := (layer_le hs d hr hl (by linarith only [ht])).trans
    (add_le_add (h₁ d .north) (h₁ d .south))
  unfold pair
  linarith only [h₂ .west,h₂ .east]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step
end
