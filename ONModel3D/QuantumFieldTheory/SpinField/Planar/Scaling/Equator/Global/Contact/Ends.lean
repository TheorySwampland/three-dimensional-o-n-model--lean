module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Chain.Clip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Polar
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Both endpoint errors are bounded independently of the arm lengths.
The same estimate applies to vertical and radial truncations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact

open Set MeasureTheory Filter
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot
open Rim.Move (Pull)

variable {S : Finset Sweep.Site → ℝ} {M α δ K r v w d : ℝ}

theorem drop_zero (S : Finset Sweep.Site → ℝ) (r w d : ℝ) :
    drop S r 0 w d = 0 := by
  have he : last r 0 d = ∅ := by simp [last,back,D]
  rw [drop,charge_eq S (window_last ..) ((window_D ..).union (window_right ..))
    (window_front ..),he,empty_union]
  ring

def Ends (S : Finset Sweep.Site → ℝ) (α δ K : ℝ) : Prop :=
  ∀ {r v w d : ℝ} {X Y : Set ℂ},
    0 < r → 0 ≤ v → 0 ≤ w → 0 < d → d ≤ δ →
    Sweep.Window X → Sweep.Window Y →
    left r v d ⊆ X → right r w d ⊆ Y → X ⊆ front r v → Y ⊆ back r w →
    contact S r (v*r) (w*r) - charge S X (D r) Y ∈ Icc 0 (K*d^α)

theorem ends_of (hs : StripEntropy S M) (he : ExteriorMonotone S)
    (hf : Inner.FlipInvariant S) (hα : 0 < α) (h : Shoulder.Estimate S .curved α) :
    ∃ δ K : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 ≤ K ∧ Ends S α δ K := by
  obtain ⟨p₀,C,hp₀,hC,hl⟩ := local_of h
  have hfac := Shell.factor_nonneg hC hα
  refine ⟨min (1/10000000) (p₀/2560), 2*Shell.factor C α,
    by positivity,(min_le_left ..).trans (by norm_num),by positivity,?_⟩
  intro r v w d X Y hr hv hw hd hu hX hY h₁ h₂ h₃ h₄
  obtain ⟨hd₀,hd₁⟩ := le_min_iff.mp hu
  have hp : 2560*d ≤ p₀ := by linarith only [hd₁]
  have hd' : d ≤ 24/25 := by linarith only [hd₀]
  have ha (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
      drop S r a b d ≤ Shell.factor C α*d^α := by
    rcases ha.eq_or_lt with heq|ha'
    · rw [← heq,drop_zero]
      positivity
    exact (Shell.bounds hs he hf hl hC hα hr ha' hb hd hd'
      ((min_le_right ..).trans hd₀)
      ((mul_le_mul_of_nonneg_left (min_le_right ..) (by norm_num)).trans hp)).1
  obtain ⟨hn,hu'⟩ := clip_le_of_subset hs hr hv hw d hX hY h₁ h₂ h₃ h₄
  refine ⟨hn,hu'.trans ?_⟩
  rw [mul_assoc,two_mul]
  exact add_le_add (ha _ _ hv hw) (ha _ _ hw hv)

theorem Ends.vertical (h : Ends S α δ K) (hr : 0 < r) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hd : 0 < d) (hu : d ≤ δ) :
    contact S r (v*r) (w*r) - clipped S r v w d ∈ Icc 0 (K*d^α) :=
  h hr hv hw hd hu (window_left ..) (window_right ..)
    Subset.rfl Subset.rfl inter_subset_left inter_subset_left

def polar (S : Finset Sweep.Site → ℝ) (r v w d : ℝ) :=
  charge S (Polar.left r v d) (D r) (Polar.right r w d)

theorem Ends.angle (h : Ends S α δ K) (hr : 0 < r) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (hd : 0 < d) (hu : d ≤ 1/2) (hd' : 2*d ≤ δ) :
    contact S r (v*r) (w*r) - polar S r v w d ∈ Icc 0 ((K*2^α)*d^α) := by
  rw [mul_assoc,← Real.mul_rpow zero_le_two hd.le]
  exact h hr hv hw (mul_pos two_pos hd) hd'
    (Polar.window_left ..) (Polar.window_right ..)
    (Polar.left_sub hr hd.le hu _) (Polar.right_sub hr hd.le hu _)
    inter_subset_left inter_subset_left

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact
end
