module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Envelope.Step
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Paying for a displacement of the interface by one rectangular test -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening

open Filter MeasureTheory Set
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Partition
open Window.Pulse.Tube (Box)
open Slot Buffer

variable {S : Finset Sweep.Site → ℝ} {Λ : ℕ → Finset Sweep.Site}
    {R : ℕ → Finset Sweep.Site → Finset Sweep.Site → ℝ}
    {r l e a δ η K b C d : ℝ} {z : ℂ} {ω : Circle × ℂ}

open Slot.Step
variable {A B H G X Z : Set ℂ} {F : Frame}

/-- Signed increment of the entropy difference across an interface.
Removing points is free by weak monotonicity. -/
def toll (S : Finset Sweep.Site → ℝ) (Z A B : Set ℂ) :=
  (average S B - average S (Z \ B)) - (average S A - average S (Z \ A))

theorem split (S : Finset Sweep.Site → ℝ) (Z A B H : Set ℂ) :
    toll S Z A B = toll S Z A H + toll S Z H B := by
  unfold toll
  ring

theorem toll_eq (S : Finset Sweep.Site → ℝ) (ha : A ⊆ B) (hb : B ⊆ Z) :
    toll S Z A B = price S (B \ A) A (Z \ B) := by
  rw [toll,price,sdiff_union_of_subset ha,show (B \ A) ∪ (Z \ B) = Z \ A by grind]
  ring

theorem drop (he : ExteriorMonotone S) (hz : Sweep.Window Z)
    (ha : Sweep.Window A) (hb : Sweep.Window B) (h : B ⊆ A) (ha' : A ⊆ Z) :
    toll S Z A B ≤ 0 := by
  have hp := Buffer.nonneg he (ha.sdiff hb) hb (hz.sdiff ha) (by grind) (by grind)
  rw [← toll_eq S h ha'] at hp
  unfold toll at *
  exact sub_nonpos.mpr (sub_nonneg.mp hp)

theorem fill (hs : Submodular S) (he : ExteriorMonotone S)
    (hz : Sweep.Window Z) (ha : Sweep.Window A) (hb : Sweep.Window B)
    (hx : Sweep.Window X) (hh : Sweep.Window H) (hg : Sweep.Window G)
    (ha' : A ⊆ Z) (hb' : B ⊆ Z) (hx' : X ⊆ Z)
    (h₀ : H ⊆ A) (h₁ : G ⊆ Z \ B) (h₂ : B \ A ⊆ X)
    (hxh : Disjoint X H) (hxg : Disjoint X G) (hhg : Disjoint H G) :
    toll S Z A B ≤ price S X H G := by
  have h₃ : A ∩ B ∪ H ⊆ A := by grind
  have h₄ : A ∩ B ∪ H ⊆ B ∪ H := by grind
  have h₅ : B ∪ H ⊆ Z := by grind
  have h₆ := (ha.inter hb).union hh
  have h₇ := hb.union hh
  rw [split S Z A B (A ∩ B ∪ H), split S Z (A ∩ B ∪ H) B (B ∪ H)]
  refine (add_le_of_nonpos_left (drop he hz ha h₆ h₃ ha')).trans ?_
  refine (add_le_of_nonpos_right (drop he hz h₇ hb subset_union_left h₅)).trans ?_
  rw [toll_eq S h₄ h₅]
  exact Step.compare hs he (h₇.sdiff h₆) hx h₆ (hz.sdiff h₇) hh hg
    (by grind) (by grind) (by grind) hxh hxg (by grind) (by grind)
    subset_union_right (by grind)

theorem move (hs : Submodular S) (he : ExteriorMonotone S)
    (hz : Sweep.Window Z) (ha : Sweep.Window A) (hb : Sweep.Window B)
    (ha' : A ⊆ Z) (hb' : B ⊆ Z) (hf : Measurable F.graph) (hf' : F.zone ⊆ Z)
    (hl : F.lower ⊆ A) (hu : Disjoint F.upper B) (h : B \ A ⊆ F.band) :
    toll S Z A B ≤ F.reading S := by
  refine fill hs he hz ha hb (F.window_band hf) (F.window_lower hf)
    (F.window_upper hf) ha' hb' (inter_subset_left.trans hf') hl ?_ h ?_ ?_ ?_
  · exact fun _ hx => ⟨hf' hx.1.1,fun hv => disjoint_left.mp hu hx hv⟩
  · exact disjoint_left.mpr fun _ hx hy => hy.2 hx
  · exact disjoint_left.mpr fun _ hx hy => hy.2 hx
  exact disjoint_left.mpr fun z hx hy => (show F.y z < F.graph (F.x z) from hx.1.2).not_ge hy.1.2

theorem terminal (he : ExteriorMonotone S) (h : SiteBound S b)
    (hz : Sweep.Window Z) (ha : Sweep.Window A) (hb : Sweep.Window B)
    (ha' : A ⊆ Z) (hb' : B ⊆ Z) :
    toll S Z A B ≤ 2 * volume.real (B \ A) * b := by
  rw [split S Z A B (A ∩ B)]
  refine (add_le_of_nonpos_left (drop he hz ha (ha.inter hb) inter_subset_left ha')).trans ?_
  rw [toll_eq S inter_subset_right hb',show B \ (A ∩ B) = B \ A by grind,price]
  have h₀ := increment h (hb.sdiff ha) (ha.inter hb)
  have h₁ := increment h (hb.sdiff ha) (hz.sdiff hb)
  linarith only [(le_abs_self _).trans h₀,(le_abs_self _).trans h₁]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening
end
