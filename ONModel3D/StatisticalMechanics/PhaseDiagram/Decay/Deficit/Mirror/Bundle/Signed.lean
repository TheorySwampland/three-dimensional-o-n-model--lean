module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Bundle.Route

/-! A single joint signed gain on the united part, with the original side prices on all other parts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Bundle

open Finset

open Finish (Pieces active mem_active subset_active)
open Price renaming coarse → cutTo

variable {ι : Type} [DecidableEq ι] {D A C H U P : Finset ι} {π : Finpartition D}

open Mirror.Insert (Rule)
open Sheet (Motion Incidence)
open Touch (Choice)
open Signed (Track)
open QFTInfra.LatticeMaximalCorrelation (Normal)

variable {Λ α : Type} [Fintype Λ] [DecidableEq Λ] [DecidableEq α]
  {R : Rule Λ α} {M : Motion R} {hit : Λ → Finset ι}
  {x : Choice R → ι → Site} {o : Choice R} {v : Normal}
  {L V : Λ → ℤ} {r g : ℕ} {p : ℤ}

open MeasureTheory
open Cumulant.Count (kernel)
open Block (side sidePrice term)
variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {n W J d : ℕ} {B Y b : ℝ} [Fintype ι]

open QFTInfra.LatticeMaximalCorrelation (IsReflectionPositiveState)

def weight (R : Rule Λ α) (z : Choice R) := ∏ l, R.weight l (z.val l)
def mass (R : Rule Λ α) := ∏ l, ∑ x ∈ R.nodes l, |R.weight l x|

omit [DecidableEq α] in
theorem weight_sum (R : Rule Λ α) : ∑ z : Choice R, |weight R z| = mass R := by
  simp only [weight,abs_prod,mass,prod_univ_sum]
  exact sum_attach (Fintype.piFinset R.nodes) (fun z => ∏ l, |R.weight l (z l)|)

theorem scale_room (hj : Merge.Levels ((n:ℝ)^20) (W:ℝ) J) (hJ : 1 ≤ J) :
    ((n:ℝ)^20)^J ≤ (⌊(W:ℝ)/(n:ℝ)^20⌋₊ : ℝ) := by
  have hx := zero_lt_one.trans hj.base
  have he : ((n:ℝ)^20)^J ≤ W/(n:ℝ)^20 := by
    rw [le_div_iff₀ hx, mul_comm]
    exact (mul_le_mul_of_nonneg_right (le_self_pow₀ hj.base.le (by decide : 60 ≠ 0))
      (by positivity)).trans (hj.room J (mem_Icc.2 ⟨hJ,le_rfl⟩))
  rw [← Nat.cast_pow, ← Nat.cast_pow] at he ⊢
  exact Nat.cast_le.2 (Nat.le_floor he)

def bonus (n d m : ℕ) (b : ℝ) (R : Rule Λ α) :=
  (n:ℝ)^(5*m) * Fee.gain n d b (Insert.price R univ)

theorem Plan.moving_le [Zero α] (h : Plan M hit D A H x o v L V p ⌊(W:ℝ)/(n:ℝ)^20⌋₊ g)
    (hr : IsReflectionPositiveState ν.toMeasure)
    (hI : Block.Input i j ν n W g B Y) (hS : Fee.Input i j ν n J W Y)
    (hj : Merge.Levels ((n:ℝ)^20) (W:ℝ) J)
    (ha : Block.Allowed π A C) (hn : 1 ≤ n) (hd : 2 * #D ≤ d) (hd' : d ≤ n)
    (hb : mass R ≤ b) :
    |moving i j ν π H x (weight R)| ≤ bonus n d #D b R *
      price i j ν n W Y A C (x o) (core π H) := by
  let E := core π H
  have hsu : E ⊆ D := core_subset π H
  have hen : 1 ≤ Fintype.card ↥E := by rw [Fintype.card_coe]; exact card_pos.2 (h.active π)
  have hw : 1 ≤ (W:ℝ) := by exact_mod_cast hI.w
  have hsize : Fintype.card ↥E ≤ #D := by rw [Fintype.card_coe]; exact card_le_card hsu
  have he := Corridor.point hS (h.route (subset_core π h.subset) hsu) hw hI.y hj
    (p := p) (fun z k => h.plane z k (hsu k.2))
    (h.openPair E (scale_room hj)) (fun _ => rfl) (h.face.steep hr)
    (family_ok ha H) family_none (family_hit π H) (family_cover π H)
    (family_sum π H).le hen ((Nat.mul_le_mul_left 2 hsize).trans hd) hd'
    ((weight_sum R).trans_le hb) (cutTo C E)
  rw [initial_eq, h.front_eq hsu, ← Block.coarse_compl] at he
  refine he.trans (mul_le_mul_of_nonneg_right ?_ (price_nonneg hI.y _ _ _ _))
  have hb' : 0 ≤ b := le_trans (sum_nonneg fun _ _ => abs_nonneg _) ((weight_sum R).trans_le hb)
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by exact_mod_cast hn) (Nat.mul_le_mul_left _ hsize))
      (Fee.gain_nonneg _ _ hb' (Insert.price_nonneg _ _))

theorem Plan.signed_le [Zero α] (h : Plan M hit D A H x o v L V p ⌊(W:ℝ)/(n:ℝ)^20⌋₊ g)
    (hr : IsReflectionPositiveState ν.toMeasure)
    (hI : Block.Input i j ν n W g B Y) (hS : Fee.Input i j ν n J W Y)
    (hj : Merge.Levels ((n:ℝ)^20) (W:ℝ) J)
    (ha : Block.Allowed π A C) (hn : 1 ≤ n) (hd : 2 * #D ≤ d) (hd' : d ≤ n)
    (hb : mass R ≤ b) :
    |signed i j ν π x (weight R)| ≤ bonus n d #D b R *
      ∏ P ∈ (join (h.active π)).parts, price i j ν n W Y A C (x o) P :=
  combine hI (by omega) ha (h.active π) h.fixed h.gap
    (h.moving_le hr hI hS hj ha hn hd hd' hb)

omit [DecidableEq α] in
theorem dominated {Ω : Type} {Z : Finset Ω} {x : Ω → ι → Site} {o : ι → Site}
    (h : Block.Input i j ν n W g B Y) (hd : #D ≤ n) (π : Finpartition D)
    (hf : Block.Determines D A C Z x) (hb : Block.Determines D Aᶜ C Z x)
    (hi : ∀ z ∈ Z, ∀ z' ∈ Z, (∀ i ∈ D, x z i = x z' i) → z = z')
    (ho : ∀ z ∈ Z, ∀ a ∈ D, ∀ c, |(x z a c:ℝ) - o a c| ≤ W)
    {K : ℝ} {F : Ω → ℝ}
    (hF : ∀ z ∈ Z, |F z| ≤ K * ∏ P ∈ π.parts, price i j ν n W Y A C (x z) P) :
    (∑ z ∈ Z, |F z|)^2 ≤ K^2 * Mixed.bill B W Y n #D #(cutTo C D) := by
  have he := sum_le_sum hF
  rw [← mul_sum] at he
  refine (pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) he 2).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (position_sum h hd π hf hb hi ho) (sq_nonneg _)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Bundle
end
