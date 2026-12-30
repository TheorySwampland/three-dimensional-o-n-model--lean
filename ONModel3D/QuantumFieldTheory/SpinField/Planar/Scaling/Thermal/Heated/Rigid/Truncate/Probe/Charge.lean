module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Box.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Panel.Component
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Panel.Balance

/-! Uniform mean square bound for a free volume spin word, with coincidences included. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Probe

open Critical Filter Finset MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress Stress.Fixed Stress.Fixed.Construction
open Detect (Row freeCube)
open Length.Weak (level level_pos)
open Panel (Point)
open scoped BigOperators

variable {β D N : ℝ} {ν : Collision.State} {m n p r R : ℕ}

open NonGaussian.Bridge.Arm (readCharge)
open Panel (Labels Rep word cap normalized price coefficient_abs)
open Heat.Sign (charge coefficient)
open Reheat.Reconstruction (Balanced unbalanced expansion)

/-- Sum the finitely many possible pairing costs. -/
def budget (D : ℝ) (m : ℕ) : ℝ := 1 + ∑ k ∈ range (m+1), price D k

theorem budget_one (hD : 0 < D) (m : ℕ) : 1 ≤ budget D m :=
  le_add_of_nonneg_right (sum_nonneg fun _ _ => by unfold price; positivity)

def Fits (β D : ℝ) (r R : ℕ) : Prop :=
  ∀ k : ℕ, (𝔼 b : Labels r k, normalized (cap β R) (level β r ^ 2) k
    (word Subtype.val b)^2) ≤ price D k

private theorem charge_square (hν : Row β ν) (hD : 0 < D) (hr : 1 ≤ r)
    (hR : 2*r+1 ≤ R) (hE : Fits β D r R) (s : Fin m → Bool) :
    (𝔼 x : Fin m → Point r, readCharge ν (charge s (Subtype.val ∘ x))^2) ≤
      budget D m * (level β r ^ m)^2 := by
  have hB := budget_one hD m
  by_cases hs : Balanced s
  · obtain ⟨k,e,he⟩ := hs.arrange
    have hk : k+k = m := by simpa only [Fintype.card_fin] using Fintype.card_congr e
    let E : (Fin m → Point r) ≃ Labels r k :=
      (Equiv.arrowCongr e.symm (Equiv.refl _)).trans (Fin.appendEquiv k k).symm
    have hL := level_pos (Length.in_band hν.band) hr
    have h₀ := hE k
    simp only [normalized,div_pow,← expect_div] at h₀
    have hu : (level β r ^ 2)^k = level β r ^ m := by rw [← pow_mul,two_mul,hk]
    rw [div_le_iff₀ (by positivity),hu] at h₀
    have h₁ : price D k ≤ budget D m :=
      (single_le_sum (f := price D) (fun _ _ => by unfold price; positivity)
        (mem_range.mpr (by omega : k < m+1))).trans (le_add_of_nonneg_left zero_le_one)
    refine le_trans ?_ (h₀.trans (mul_le_mul_of_nonneg_right h₁ (sq_nonneg _)))
    refine (Fintype.expect_equiv E _ (fun b => readCharge ν (word Subtype.val b)^2)
      (fun x => ?_)).le.trans (expect_le_expect fun b _ => ?_)
    · rw [← Insertion.charge_reindex e,he,← Exterior.gridWord_eq]
      rfl
    have h := (show Rep r k (word Subtype.val b) from ⟨b,rfl⟩).row hν hR
    rw [one_mul,← read_cosine] at h
    exact (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) h 2)
  have ha : Length.Return.Active ν := ⟨β,Length.in_band hν.band,hν.state⟩
  simp only [unbalanced ha hs,zero_pow (by decide : 2 ≠ 0),expect_const_zero]
  exact mul_nonneg (zero_le_one.trans hB) (sq_nonneg _)

private theorem spin_sign (hν : Row β ν) (l : Fin m → Fin 2) (x : Fin m → Site) :
    spinMoment ν l x ^ 2 ≤ 𝔼 s : Fin m → Bool, readCharge ν (charge s x)^2 := by
  have ha : Length.Return.Active ν := ⟨β,Length.in_band hν.band,hν.state⟩
  have h : spinMoment ν l x = 𝔼 s : Fin m → Bool, coefficient s l * readCharge ν (charge s x) := by
    rw [Fintype.expect_eq_sum_div_card,← expansion ha]
    simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat]
    field_simp
  rw [h]
  refine (expect_mul_sq_le_sq_mul_sq _ _ _).trans (mul_le_of_le_one_left
    (expect_nonneg fun _ _ => sq_nonneg _) ?_)
  refine (expect_le_expect fun s _ => ?_).trans_eq (Fintype.expect_const (ι := Fin m → Bool) 1)
  exact (sq_abs _).symm.le.trans (pow_le_one₀ (abs_nonneg _) (coefficient_abs s l))

theorem spin_square (hν : Row β ν) (hD : 0 < D) (hr : 1 ≤ r) (hR : 2*r+1 ≤ R)
    (hE : Fits β D r R) (l : Fin m → Fin 2) :
    (𝔼 x : Fin m → Point r, spinMoment (freeCube β R) l (Subtype.val ∘ x)^2) ≤
      budget D m * (level β r ^ m)^2 := by
  have h (x : Fin m → Point r) := Detect.ContactGrid.spinMoment_volume_le hν
    (x := Subtype.val ∘ x) (Λ := box (4*R))
    (fun j => Cut.box_subset (by omega) (x j).property) l
  refine (expect_le_expect fun x _ => (sq_abs _).symm.le.trans
    ((pow_le_pow_left₀ (abs_nonneg _) (h x) 2).trans (spin_sign hν _ _))).trans ?_
  rw [expect_comm]
  exact (expect_le_expect fun s _ => charge_square hν hD hr hR hE s).trans_eq
    (Fintype.expect_const _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Truncate.Probe
end
