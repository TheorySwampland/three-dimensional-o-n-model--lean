module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Center.Input

/-! Every block either stays in ordinary slots or pays for at least one exceptional
or distinguished slot. The width is charged once on the unique block containing it. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Center

open Finset

variable {J : Type} [DecidableEq J] {B T : Finset J} {e : J}
  {s w A M u γ g : ℝ} {R r : ℕ} {p t : ℤ} {X : J → Finset Site}

def pay (M : ℝ) := 2*M + 10

def ordinary [Fintype J] (T : Finset J) (e : J) : Finset J := (insert e T)ᶜ

def shade (e : J) (u : ℝ) (B : Finset J) : ℝ := if e ∈ B then u else 1

def rates (r : ℕ) (M g : ℝ) (T : Finset J) (e : J) (u γ : ℝ) : J → ℝ :=
  marked e (u^γ) (price r g (pay M) (insert e T))

theorem rates_nonneg (hu : 0 ≤ u) (hg : 0 ≤ g) (a : J) : 0 ≤ rates r M g T e u γ a :=
  marked_nonneg (by positivity) (price_nonneg hg _ _) _ _

theorem rates_eq [Fintype J] {a : J} (ha : a ∈ ordinary T e) : rates r M g T e u γ a = g := by
  have hi := mem_compl.mp ha
  have he : a ≠ e := fun h => hi (mem_insert.mpr (.inl h))
  simp [rates,marked,price,he,hi]

theorem rates_mul (z : ℝ) :
    (fun a => z * rates r M g T e u γ a) = rates r M (z*g) T e u γ := by
  funext a
  simp only [rates,marked,price,mul_assoc]

theorem rates_prod :
    ∏ i ∈ B, rates r M g T e u γ i =
      g^#B * (r:ℝ)^(pay M*#(B ∩ insert e T)) * (shade e u B)^γ := by
  rw [rates,marked_price,shade]
  split_ifs <;> simp

theorem rates_lower (hr : 1 ≤ r) (hg : 2 ≤ g) (hu : 0 ≤ u) :
    (r:ℝ)^(-(#B:ℝ) + pay M*#(B ∩ insert e T)) * (shade e u B)^γ ≤
      ∏ i ∈ B, rates r M g T e u γ i / (2*r) := by
  have h₁ := marked_lower (A := B) (e := e) hr hg (pay M) (insert e T)
    (Real.rpow_nonneg hu γ)
  unfold rates shade
  split_ifs with h
  · rwa [ite_eq_left h] at h₁
  · rw [Real.one_rpow]
    rwa [ite_eq_right h] at h₁

theorem paid [Fintype J] (hM : 1 ≤ M) (h₃ : #B ≤ 3) (hb : ¬B ⊆ ordinary T e) :
    M+1 ≤ -(#B:ℝ) + pay M * #(B ∩ insert e T) := by
  obtain ⟨i,hi,hn⟩ := not_subset.mp hb
  have ht : i ∈ insert e T := not_not.mp (fun hn' => hn (mem_compl.mpr hn'))
  have hh : 1 ≤ #(B ∩ insert e T) := card_pos.mpr ⟨i,mem_inter.mpr ⟨hi,ht⟩⟩
  have ht' : (1:ℝ) ≤ #(B ∩ insert e T) := by exact_mod_cast hh
  have hb' : (#B:ℝ) ≤ 3 := by exact_mod_cast h₃
  unfold pay
  nlinarith

/-- The exceptional slots in a restriction. -/
def localT (B T : Finset J) : Finset ↥B := univ.filter fun a => a.val ∈ T

theorem local_card : #(localT B T) = #(B ∩ T) := by
  exact card_bij (fun i _ => i.val)
    (fun i hi => mem_inter.mpr ⟨i.property,(mem_filter.mp hi).2⟩)
    (fun _ _ _ _ he => Subtype.ext he) (fun _ hi =>
      ⟨⟨_,(mem_inter.mp hi).1⟩,mem_filter.mpr ⟨mem_univ _,(mem_inter.mp hi).2⟩,rfl⟩)

theorem local_count (e : J) : #(localT B T) ≤ #(B ∩ insert e T) := by
  rw [local_card]
  exact card_le_card (inter_subset_inter_left (subset_insert _ _))

theorem Range.local_positions {D : Finset Site} (h : Range D A R r p X T e t u)
    (a : ↥B) : X a.val ⊆ portion D A R r p (localT B T) a := by
  simpa [portion,localT] using h.positions a.val

theorem Range.local_mark (h : Range (slab s w R) A R r p X T e t u)
    (hb : B.Nonempty) :
    ∃ (a : ↥B) (t' : ℤ), 1/R ≤ shade e u B ∧ shade e u B ≤ 1 ∧
      (∀ x ∈ X a.val, x 0 ∈ levels t' (shade e u B) R) := by
  unfold shade
  by_cases he : e ∈ B
  · rw [ite_eq_left he]
    exact ⟨⟨e,he⟩,t,h.lower,h.upper,h.level⟩
  · rw [ite_eq_right he]
    obtain ⟨a,ha⟩ := hb
    exact ⟨⟨a,ha⟩,0,h.lower.trans h.upper,le_rfl,fun _ hx => all_levels (h.sub _ hx)⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Center
end
