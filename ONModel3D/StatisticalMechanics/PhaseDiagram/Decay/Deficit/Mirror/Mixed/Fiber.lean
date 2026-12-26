module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Mixed.Basic
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Model.Spread

/-! Counting the free coarse coordinates in a fiber. In a narrow block one of the
coordinates is replaced by its difference from another center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Mixed

open Finset

variable {ι β : Type} [DecidableEq β] {X : Finset (ι → Site)}
  {C : Finset ι} {p : (ι → Site) → β} {L : ℝ}

/-- Equality of the fine data fixes the positions outside the coarse index set. -/
def Fixed (X : Finset (ι → Site)) (p : (ι → Site) → β) (C : Finset ι) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, p x = p y → ∀ i ∉ C, x i = y i

omit [DecidableEq β] in
theorem Fixed.mono (h : Fixed X p C) {Y : Finset (ι → Site)} (hy : Y ⊆ X) : Fixed Y p C :=
  fun _ hx _ hz => h _ (hy hx) _ (hy hz)

theorem card_fiber {F : (ι → Site) → ι → Site} {r : ι → ℝ}
    (hr : ∀ i ∈ C, 1 ≤ r i)
    (hF : ∀ x ∈ X, ∀ i ∈ C, ∀ c, |(F x i c : ℝ)| ≤ r i)
    (hi : ∀ x ∈ X, ∀ y ∈ X, p x = p y → (∀ i ∈ C, F x i = F y i) → x = y)
    (v : β) : (#{x ∈ X | p x = v} : ℝ) ≤ ∏ i ∈ C, (3 * r i)^3 := by
  classical
  let V := fun i : ↥C => Table.Smooth.box ⌊r i⌋₊
  have ha : #{x ∈ X | p x = v} ≤ #(Fintype.piFinset V) := by
    refine card_le_card_of_injOn (fun x (i : ↥C) => F x i) ?_ ?_
    · intro x hx
      refine Fintype.mem_piFinset.2 fun i => Cumulant.Model.mem_box.2 fun c => ?_
      have h := hF x (mem_filter.1 hx).1 i i.2 c
      rw [← Int.cast_abs] at h
      have h₁ : ((|F x i c|.toNat):ℝ) ≤ r i := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg (abs_nonneg _)]
        exact h
      have h₂ := Int.ofNat_le.2 (Nat.le_floor h₁)
      rwa [Int.toNat_of_nonneg (abs_nonneg _)] at h₂
    · intro x hx y hy e
      obtain ⟨hx,hx'⟩ := mem_filter.1 hx
      obtain ⟨hy,hy'⟩ := mem_filter.1 hy
      exact hi x hx y hy (hx'.trans hy'.symm) fun i h => congrFun e ⟨i,h⟩
  refine (Nat.cast_le.2 ha).trans ?_
  rw [Fintype.card_piFinset, Nat.cast_prod, ← prod_coe_sort C (fun i => (3 * r i)^3)]
  refine prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun i _ => ?_
  rw [Cumulant.Model.card_cube]
  push_cast
  have hb := hr i i.2
  exact pow_le_pow_left₀ (by positivity) (by linarith [Nat.floor_le (zero_le_one.trans hb)]) _

theorem Fixed.card (h : Fixed X p C) (hL : 1 ≤ L) {o : ι → Site}
    (hx : ∀ x ∈ X, ∀ i ∈ C, ∀ c, |(x i c : ℝ) - o i c| ≤ L) (v : β) :
    (#{x ∈ X | p x = v}:ℝ) ≤ (3*L)^(3*#C) := by
  have h₁ := card_fiber (p := p) (X := X) (C := C) (r := fun _ => L)
    (F := fun x i => x i - o i) (fun _ _ => hL)
    (fun x hx' i hi c => by simpa using hx x hx' i hi c) (fun x hx' y hy he hf =>
      funext fun i => by
        by_cases hi : i ∈ C
        · exact sub_left_inj.1 (hf i hi)
        · exact h _ hx' _ hy he i hi) v
  rwa [prod_const, ← pow_mul] at h₁

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Mixed
end
