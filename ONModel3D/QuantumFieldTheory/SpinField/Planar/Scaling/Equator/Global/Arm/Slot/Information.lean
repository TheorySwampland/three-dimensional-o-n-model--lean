module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Geometry
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Conditional information sampled on one plane lattice

The chain rule and all the monotonicity statements below use a common
sample in every term. No independence of the different regions enters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot

open MeasureTheory Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep

variable {S : Finset Sweep.Site → ℝ} {b r v w l ε : ℝ} {z : ℂ}

def charge (S : Finset Sweep.Site → ℝ) (X H Y : Set ℂ) :=
  ∫ ω, cmi S (sites ω X) (sites ω H) (sites ω Y) ∂Sweep.law

variable {X Y Z H P Q : Set ℂ}

theorem charge_eq (S : Finset Sweep.Site → ℝ) (hx : Sweep.Window X)
    (hh : Sweep.Window H) (hy : Sweep.Window Y) :
    charge S X H Y = average S (X ∪ H) + average S (H ∪ Y) -
      average S H - average S (X ∪ H ∪ Y) := by
  have h₁ := integrable_sites S (hx.union hh)
  have h₂ := integrable_sites S (hh.union hy)
  have h₃ := integrable_sites S hh
  have h₄ := integrable_sites S ((hx.union hh).union hy)
  have ha := h₁.add h₂
  have hb := ha.sub h₃
  simp only [Pi.add_def,Pi.sub_def] at ha hb
  unfold charge Sweep.average
  rw [← integral_add h₁ h₂,← integral_sub ha h₃,← integral_sub hb h₄]
  simp only [sites_union (hx.union hh).bounded hy.bounded,sites_union hx.bounded hh.bounded,
    sites_union hh.bounded hy.bounded,cmi]

theorem charge_nonneg (hs : Submodular S) (hx : Sweep.Window X)
    (hy : Sweep.Window Y) (hd : Disjoint X Y) : 0 ≤ charge S X H Y :=
  integral_nonneg fun ω => hs.cmi_nonneg_of_disjoint (sites_disjoint hx hy hd ω)

theorem charge_symm (S : Finset Sweep.Site → ℝ) (X H Y : Set ℂ) :
    charge S X H Y = charge S Y H X :=
  integral_congr_ae (.of_forall fun _ => cmi_symm ..)

theorem chain (S : Finset Sweep.Site → ℝ) (hx : Sweep.Window X) (hh : Sweep.Window H)
    (hy : Sweep.Window Y) (hz : Sweep.Window Z) :
    charge S X H (Y ∪ Z) = charge S X H Y + charge S X (H ∪ Y) Z := by
  rw [charge_eq S hx hh (hy.union hz),charge_eq S hx hh hy,charge_eq S hx (hh.union hy) hz]
  simp only [union_assoc]
  ring

theorem chain_left (S : Finset Sweep.Site → ℝ) (hx : Sweep.Window X) (hy : Sweep.Window Y)
    (hh : Sweep.Window H) (hz : Sweep.Window Z) :
    charge S (X ∪ Y) H Z = charge S X H Z + charge S Y (H ∪ X) Z := by
  rw [charge_symm,chain S hz hh hx hy,charge_symm S Z H X,charge_symm S Z (H ∪ X) Y]

theorem mutual_left (S : Finset Sweep.Site → ℝ)
    (hp : Sweep.Window P) (hx : Sweep.Window X) (hy : Sweep.Window Y) :
    mutualCost S (P ∪ X) Y = mutualCost S P Y + charge S X P Y := by
  rw [charge_eq S hx hp hy,mutualCost,mutualCost,union_comm P X]
  ring

theorem mutual_nonneg (hs : StripEntropy S b) (hx : Sweep.Window X)
    (hy : Sweep.Window Y) (hd : Disjoint X Y) : 0 ≤ mutualCost S X Y := by
  have h := average_submodular hs.submod hx hy
  have he : average S ∅ = 0 := by
    have hh : Sweep.Window (∅ : Set ℂ) := ⟨MeasurableSet.empty, Bornology.isBounded_empty⟩
    have ho (ω : Circle × ℂ) : sites ω ∅ = ∅ := by
      ext i
      simp [mem_sites hh.bounded]
    simp [Sweep.average,ho,hs.empty]
  rw [Set.disjoint_iff_inter_eq_empty.mp hd,he,zero_add] at h
  exact sub_nonneg.mpr h

theorem four (S : Finset Sweep.Site → ℝ)
    (hp : Sweep.Window P) (hx : Sweep.Window X) (hq : Sweep.Window Q) (hy : Sweep.Window Y) :
    charge S X (P ∪ Q) Y =
      mutualCost S (P ∪ X) (Q ∪ Y) - mutualCost S P (Q ∪ Y) -
        mutualCost S (P ∪ X) Q + mutualCost S P Q := by
  rw [mutual_left S hp hx (hq.union hy), mutual_left S hp hx hq,chain S hx hp hq hy]
  ring

theorem charge_le (hs : StripEntropy S b)
    (hp : Sweep.Window P) (hx : Sweep.Window X) (hq : Sweep.Window Q) (hy : Sweep.Window Y)
    (hd : Disjoint (P ∪ X) (Q ∪ Y)) :
    charge S X (P ∪ Q) Y ≤ mutualCost S (P ∪ X) (Q ∪ Y) := by
  rw [mutual_left S hp hx (hq.union hy),chain S hx hp hq hy]
  have h₁ := mutual_nonneg hs hp (hq.union hy) (hd.mono_left subset_union_left)
  have h₂ := charge_nonneg (H := P) hs.submod hx hq
    (hd.mono subset_union_right subset_union_left)
  linarith only [h₁,h₂]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot
end
