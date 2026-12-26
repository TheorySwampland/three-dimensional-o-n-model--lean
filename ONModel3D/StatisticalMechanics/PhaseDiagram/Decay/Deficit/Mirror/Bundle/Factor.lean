module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Bundle.Lift

/-! The two positive factors on each part and their common position bound. The partition may already contain a united part. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Bundle

open Finset

open Finish (Pieces active mem_active subset_active)
open Price renaming coarse → cutTo

variable {ι : Type} [DecidableEq ι] {D A C H U P : Finset ι} {π : Finpartition D}

open MeasureTheory
open Cumulant.Count (kernel)
open Block (side sidePrice term)
variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {n W g : ℕ} {B Y : ℝ} {p : ℤ} [Fintype ι]

def half (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (n W : ℕ)
    (Y : ℝ) (A C : Finset ι) (x : ι → Site) (P : Finset ι) :=
  Price.factor i j ν n W Y (cutTo (cutTo C P) (cutTo A P)) (side P A x)

def price (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N)) (n W : ℕ)
    (Y : ℝ) (A C : Finset ι) (x : ι → Site) (P : Finset ι) :=
  half i j ν n W Y A C x P * half i j ν n W Y Aᶜ C x P

theorem price_nonneg (hY : 0 ≤ Y) (A C : Finset ι) (x : ι → Site) (P : Finset ι) :
    0 ≤ price i j ν n W Y A C x P :=
  mul_nonneg (Price.factor_nonneg hY _ _) (Price.factor_nonneg hY _ _)

theorem price_eq (π : Finpartition D) (A C : Finset ι) (x : ι → Site) :
    ∏ P ∈ π.parts, price i j ν n W Y A C x P =
      sidePrice i j ν n W Y π A C (side D A x) *
        sidePrice i j ν n W Y π Aᶜ C (side D Aᶜ x) := by
  rw [← prod_coe_sort π.parts, sidePrice, sidePrice, ← prod_mul_distrib]
  rfl

theorem one (h : Block.Input i j ν n W g B Y) (hd : #D ≤ n) (ha : Block.Allowed π A C)
    {x : ι → Site} (hP : P ∈ π.parts) (hx : Block.Gap P A p g x) :
    |kernel i j ν (fun t : ↥P => x t)| ≤ price i j ν n W Y A C x P := by
  have h₁ := h.point p ↥P (by rw [Fintype.card_coe]; exact (ha P hP).1)
    (by rw [Fintype.card_coe]; exact (card_le_card (π.subset hP)).trans hd)
    (fun t => x t) (cutTo A P) (cutTo C P) (hx.plane subset_rfl) (ha.coarse hP)
  rw [← Block.coarse_compl] at h₁
  exact h₁

theorem position_sum {α : Type} {Z : Finset α} {x : α → ι → Site} {o : ι → Site}
    (h : Block.Input i j ν n W g B Y) (hd : #D ≤ n) (π : Finpartition D)
    (hf : Block.Determines D A C Z x) (hb : Block.Determines D Aᶜ C Z x)
    (hi : ∀ z ∈ Z, ∀ z' ∈ Z, (∀ i ∈ D, x z i = x z' i) → z = z')
    (ho : ∀ z ∈ Z, ∀ a ∈ D, ∀ c, |(x z a c:ℝ) - o a c| ≤ W) :
    (∑ z ∈ Z, ∏ P ∈ π.parts, price i j ν n W Y A C (x z) P)^2 ≤
      Mixed.bill B W Y n #D #(cutTo C D) := by
  let u := fun z => side D A (x z)
  let v := fun z => side D Aᶜ (x z)
  have hj (z) (hz : z ∈ Z) (z') (hz' : z' ∈ Z) (hu : u z = u z') (hv : v z = v z') : z = z' := by
    refine hi z hz z' hz' fun k hk => ?_
    by_cases ha : k ∈ A
    · exact Block.side_equal hu k hk ha
    · exact Block.side_equal hv k hk (mem_compl.2 ha)
  have he := Mixed.pair_inj (p := Block.read D A C Z x) (q := Block.read D Aᶜ C Z x)
    (F := sidePrice i j ν n W Y π A C) (G := sidePrice i j ν n W Y π Aᶜ C)
    (H := fun z => ∏ P ∈ π.parts, price i j ν n W Y A C (x z) P)
    (fun z hz => mem_image_of_mem u hz) (fun z hz => mem_image_of_mem v hz) hj
    (fun _ hz => (hf.read_eq hz).trans (hb.read_eq hz).symm) fun z _ => by
      rw [price_eq,abs_mul]
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs,mul_pow] at h₁
  refine h₁.trans ((mul_le_mul (h.realized hd π hf ho) (h.realized hd π hb ho)
    (sq_nonneg _) (Mixed.bill_nonneg (Nat.cast_nonneg _))).trans_eq ?_)
  exact Block.bill_pair A C D

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Bundle
end
