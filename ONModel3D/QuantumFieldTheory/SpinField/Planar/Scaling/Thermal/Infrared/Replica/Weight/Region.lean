module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Weight.Price

/-! Slots with disjoint macroscopic support cost only a
fixed constant per leg across different slots. Within a slot one has
to retain the signs of the copies. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Weight

open Finset

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Length.Return (Active)
open Matching (charge)
open NonGaussian (twoPoint)
open NonGaussian.Dipole (corr corr_inv)
variable {ν : Collision.State} {z D C B : ℝ} {P Q : XY.Charge Site}
    {S T : Set Site} {n m : ℕ}

variable {I J : Type} [Fintype I] [Fintype J] {U : I → Set Site}
    {H : I → Site → Site → ℝ}

structure Region (ν : Collision.State) (z D : ℝ) (U : I → Set Site)
    (H : I → Site → Site → ℝ) : Prop where
  one : 1 ≤ D
  far : ∀ i j, i ≠ j → Apart ν z D (U i) (U j)
  lower : ∀ i x y, 1 ≤ H i x y
  symm : ∀ i x y, H i x y = H i y x
  bound : ∀ i x y, x ∈ U i → y ∈ U i → kernel ν z x y ≤ H i x y

def In (U : I → Set Site) (x : I → Site) := ∀ i, x i ∈ U i

def flip (b : Bool) (P : XY.Charge Site) := if b then P⁻¹ else P

def sign (b a : Bool) := if b then !a else a

variable (h : Region ν z D U H)

theorem flip_charge (q : I → Bool) (x : I → Site) (b : Bool) :
    flip b (charge q x) = charge (fun i => sign b (q i)) x := by
  cases b
  · rfl
  simp only [flip,charge,ite_true,← Finset.prod_inv_distrib]
  exact Finset.prod_congr rfl fun i _ => by by_cases hq : q i = true <;> simp [sign,hq]

theorem packed (q : I → Bool) (x : J → I → Site) (b : J → Bool) :
    charge (fun p : I × J => sign (b p.2) (q p.1)) (fun p => x p.2 p.1) =
      ∏ j, flip (b j) (charge q (x j)) := by
  simp_rw [flip_charge]
  rw [charge,Fintype.prod_prod_type,Finset.prod_comm]
  rfl

include h in
theorem Region.price (q : I → Bool) (x : J → I → Site) (b : J → Bool)
    (hx : ∀ j, In U (x j)) (B : I → ℝ)
    (hw : ∀ i, ∃ w : J → ℝ, (∀ j, 1 ≤ w j) ∧
      (∀ j k, sign (b j) (q i) ≠ sign (b k) (q i) → H i (x j i) (x k i) ≤ w j * w k) ∧
      (∏ j, w j) ≤ B i) :
    Price ν z D (⋃ i, U i) (∏ j, flip (b j) (charge q (x j)))
      (Fintype.card I * Fintype.card J) (∏ i, B i) := by
  choose w h₁ h₂ h₃ using hw
  refine ⟨I × J,inferInstance,fun p => sign (b p.2) (q p.1),fun p => x p.2 p.1,
    fun p => w p.1 p.2,Fintype.card_prod I J,packed q x b,
    fun p => Set.mem_iUnion.mpr ⟨p.1,hx _ _⟩,fun _ => h₁ _ _,?_,?_⟩
  · rintro ⟨i,j⟩ ⟨l,k⟩ hh
    change kernel ν z (x j i) (x k l) ≤ D * (w i j * w l k)
    rcases eq_or_ne i l with rfl|hne
    · exact (h.bound _ _ _ (hx _ _) (hx _ _)).trans ((h₂ _ _ _ hh).trans
        (le_mul_of_one_le_left (zero_le_one.trans
          (one_le_mul_of_one_le_of_one_le (h₁ _ _) (h₁ _ _))) h.one))
    exact (h.far i l hne _ (hx _ _) _ (hx _ _)).trans
      (le_mul_of_one_le_right (zero_le_one.trans h.one)
        (one_le_mul_of_one_le_of_one_le (h₁ _ _) (h₁ _ _)))
  rw [Fintype.prod_prod_type]
  exact prod_le_prod₀ (fun i _ => prod_nonneg fun j _ => zero_le_one.trans (h₁ i j))
    (fun i _ => h₃ i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Replica.Weight
end
