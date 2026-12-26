module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Partition.Key

/-! One W-box per physical endpoint. Fine assignments are shared by the two halves,
coarse assignments are independent. This is the unnormalized position estimate (8). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Block

open Finset
open MeasureTheory
open Price (mem_coarse factor)
open Price renaming coarse → cutTo
open Mixed (mass bill Fixed)

variable {ι : Type} [DecidableEq ι] {D A C : Finset ι}
  {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {B Y : ℝ} {W n : ℕ}

variable {α : Type} {Z : Finset α} {x : α → ι → Site} {o : ι → Site}
  {g : ℕ} {p : ℤ} {π : Finpartition D}

theorem Input.realized [Fintype ι] (h : Input i j ν n W g B Y) (hd : #D ≤ n)
    (π : Finpartition D) (hf : Determines D A C Z x)
    (ho : ∀ z ∈ Z, ∀ a ∈ D, ∀ c, |(x z a c:ℝ) - o a c| ≤ W) :
    mass (Z.image fun z => side D A (x z)) (read D A C Z x) (sidePrice i j ν n W Y π A C) ^ 2 ≤
      bill B W Y n #(cutTo A D) #(cutTo (cutTo C D) (cutTo A D)) := by
  refine h.side_mass hd π hf.fixed (side D A o) fun u hu a c => ?_
  obtain ⟨z,hz,rfl⟩ := mem_image.1 hu
  exact ho z hz _ a.1.2 c

/-- The `ℓ¹` sum of the absolute values of the products on one partition. -/
theorem Input.term_sum [Fintype ι] (h : Input i j ν n W g B Y) (hd : #D ≤ n)
    (hπ : Allowed π A C) (hf : Determines D A C Z x) (hb : Determines D Aᶜ C Z x)
    (hi : ∀ z ∈ Z, ∀ z' ∈ Z, (∀ i ∈ D, x z i = x z' i) → z = z')
    (hg : ∀ z ∈ Z, Gap D A p g (x z))
    (ho : ∀ z ∈ Z, ∀ a ∈ D, ∀ c, |(x z a c:ℝ) - o a c| ≤ W) :
    (∑ z ∈ Z, |term i j ν π (x z)|)^2 ≤ bill B W Y n #D #(cutTo C D) := by
  let u := fun z => side D A (x z)
  let v := fun z => side D Aᶜ (x z)
  have hj (z) (hz : z ∈ Z) (z') (hz' : z' ∈ Z) (hu : u z = u z') (hv : v z = v z') : z = z' := by
    refine hi z hz z' hz' fun k hk => ?_
    by_cases ha : k ∈ A
    · exact side_equal hu k hk ha
    · exact side_equal hv k hk (mem_compl.2 ha)
  have he := Mixed.pair_inj (p := read D A C Z x) (q := read D Aᶜ C Z x)
    (F := sidePrice i j ν n W Y π A C) (G := sidePrice i j ν n W Y π Aᶜ C)
    (H := fun z => |term i j ν π (x z)|)
    (fun z hz => mem_image_of_mem u hz) (fun z hz => mem_image_of_mem v hz) hj
    (fun _ hz => (hf.read_eq hz).trans (hb.read_eq hz).symm) fun z hz => by
      rw [abs_abs, abs_of_nonneg (sidePrice_nonneg h.y π A C _),
        abs_of_nonneg (sidePrice_nonneg h.y π Aᶜ C _)]
      exact h.term_le hd hπ (hg z hz)
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs, mul_pow] at h₁
  refine h₁.trans ((mul_le_mul (h.realized hd π hf ho) (h.realized hd π hb ho)
    (sq_nonneg _) (Mixed.bill_nonneg (Nat.cast_nonneg _))).trans_eq ?_)
  exact bill_pair A C D

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Block
end
