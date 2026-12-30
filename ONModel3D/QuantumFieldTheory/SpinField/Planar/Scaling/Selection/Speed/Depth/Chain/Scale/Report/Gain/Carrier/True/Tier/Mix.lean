module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Load
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Order.PiLex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Two sensors of the same cells, a finer and a coarser one. The mixed
sensor reads the finer letter on a chosen set of cells and the coarser
one elsewhere, the unused letter is a private coin. The logarithmic
integrals of the two sensors differ by a sum over cells, in which the
letters of one cell are exchanged after all earlier cells. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Tier

open Finset Function MeasureTheory StatisticalMechanics NonGaussian
open Recovery.Letter (Sensor)
open Stress.Fixed.Construction.Mesh.Root
open Block (tile region)
open UniqueCFT.Report (Law)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {F C : Type} [Fintype F] [Fintype C] [Nonempty F] [Nonempty C] {o : Site} {L : ℕ}

/-- The finer letter with a private coin, or the reverse. -/
def pairLaw (fine : Bool) (p : Law F) (q : Law C) : Law (F × C) where
  mass a := if fine then p.mass a.1*(Fintype.card C:ℝ)⁻¹ else (Fintype.card F:ℝ)⁻¹*q.mass a.2
  positive a := by
    have h₁ : (0:ℝ) < Fintype.card C := by exact_mod_cast Fintype.card_pos
    have h₂ : (0:ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
    have h₃ := p.positive a.1
    have h₄ := q.positive a.2
    split_ifs <;> positivity
  total := by
    have h₁ : (Fintype.card C:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have h₂ : (Fintype.card F:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    rw [Fintype.sum_prod_type]
    split_ifs
    · simp only [sum_const,card_univ,nsmul_eq_mul]
      rw [← p.total]
      exact sum_congr rfl fun a _ => by field_simp
    · simp only [← mul_sum,q.total,sum_const,card_univ,nsmul_eq_mul,mul_one]
      exact mul_inv_cancel₀ h₂

/-- Finer letters on S, coarser letters elsewhere. -/
def mix (P : Sensor F o L) (Q : Sensor C o L) (S : Set Site) : Sensor (F × C) o L where
  read σ i := pairLaw (decide (i ∈ S)) (P.read σ i) (Q.read σ i)
  measurable i a := by
    unfold pairLaw
    dsimp only
    split_ifs
    · exact (P.measurable i a.1).mul_const _
    · exact (Q.measurable i a.2).const_mul _
  support i a := by
    intro σ τ h
    have h₁ : (P.read σ i).mass a.1 = (P.read τ i).mass a.1 := P.support i a.1 h
    have h₂ : (Q.read σ i).mass a.2 = (Q.read τ i).mass a.2 := Q.support i a.2 h
    simp only [pairLaw,h₁,h₂]

variable {P : Sensor F o L} {Q : Sensor C o L} {S S' : Set Site} {T : Finset Site}

theorem mix_in {i : Site} (h : i ∈ S) (σ : Ω) (a : F × C) :
    ((mix P Q S).read σ i).mass a = (P.read σ i).mass a.1*(Fintype.card C:ℝ)⁻¹ := by
  simp [mix,pairLaw,h]

theorem mix_out {i : Site} (h : i ∉ S) (σ : Ω) (a : F × C) :
    ((mix P Q S).read σ i).mass a = (Fintype.card F:ℝ)⁻¹*(Q.read σ i).mass a.2 := by
  simp [mix,pairLaw,h]

theorem mix_floor {κ : ℝ} (hκ : 0 < κ) (hP : Floor P κ) (hQ : Floor Q κ) (S : Set Site) :
    Floor (mix P Q S) (κ*((Fintype.card F:ℝ)*Fintype.card C)⁻¹) := by
  intro σ i a
  have h₁ : (1:ℝ) ≤ Fintype.card C := by exact_mod_cast Fintype.card_pos
  have h₂ : (1:ℝ) ≤ Fintype.card F := by exact_mod_cast Fintype.card_pos
  have h₃ : (Fintype.card F:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h₂
  have h₄ : (Fintype.card C:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h₁
  have h₅ : (0:ℝ) < (Fintype.card F:ℝ)⁻¹ := by positivity
  have h₆ : (0:ℝ) < (Fintype.card C:ℝ)⁻¹ := by positivity
  rw [mul_inv]
  by_cases h : i ∈ S
  · rw [mix_in h]
    calc
      _ = κ*(Fintype.card F:ℝ)⁻¹*(Fintype.card C:ℝ)⁻¹ := by ring
      _ ≤ κ*1*(Fintype.card C:ℝ)⁻¹ := by gcongr
      _ ≤ _ := by rw [mul_one]; exact mul_le_mul_of_nonneg_right (hP σ i a.1) h₆.le
  · rw [mix_out h]
    calc
      _ = (Fintype.card F:ℝ)⁻¹*(κ*(Fintype.card C:ℝ)⁻¹) := by ring
      _ ≤ (Fintype.card F:ℝ)⁻¹*(κ*1) := by gcongr
      _ ≤ _ := by rw [mul_one]; exact mul_le_mul_of_nonneg_left (hQ σ i a.2) h₅.le

/-- Only the choice of the cells inside the set matters. -/
theorem load_mix_congr (h : ∀ i ∈ T, i ∈ S ↔ i ∈ S') (z : Site → F × C) (σ : Ω) :
    load (mix P Q S) z T σ = load (mix P Q S') z T σ := by
  have he : chance (mix P Q S) z T = chance (mix P Q S') z T := funext fun τ =>
    prod_congr rfl fun i hi => by
      by_cases hs : i ∈ S
      · rw [mix_in hs,mix_in ((h i hi).mp hs)]
      · rw [mix_out hs,mix_out (mt (h i hi).mpr hs)]
  rw [load,load,he]

omit [Nonempty F] [Nonempty C] in
private theorem load_scale {A : Type} [Fintype A] {R : Sensor (F × C) o L} {P : Sensor A o L} (π : F × C → A) (c : ℝ)
    (hc : 0 < c) (z : Site → F × C) (h : ∀ i ∈ T, ∀ τ, (R.read τ i).mass (z i) = c*(P.read τ i).mass (π (z i)))
    (σ : Ω) : load R z T σ = load P (π ∘ z) T σ + T.card*Real.log c := by
  have he : chance R z T = fun τ => c^T.card*chance P (π ∘ z) T τ := funext fun τ => by
    rw [chance,chance,prod_congr rfl fun i hi => h i hi τ,prod_mul_distrib,prod_const]
    rfl
  have ht : total (region o L T) (fun τ => c^T.card*chance P (π ∘ z) T τ) σ =
      c^T.card*total (region o L T) (chance P (π ∘ z) T) σ :=
    total_pull (fun _ _ _ => rfl) _ _
  have hp : 0 < total (region o L T) (chance P (π ∘ z) T) σ :=
    total_pos (chance_bounded ..) (chance_pos P _ T) _ _
  rw [load,he,ht,Real.log_mul (by positivity) hp.ne',Real.log_pow,load]
  ring

theorem load_mix_out (h : ∀ i ∈ T, i ∉ S) (z : Site → F × C) (σ : Ω) : load (mix P Q S) z T σ =
    load Q (Prod.snd ∘ z) T σ + T.card*Real.log (Fintype.card F:ℝ)⁻¹ := by
  have h₂ : (0:ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  exact load_scale Prod.snd _ (by positivity) z (fun i hi τ => mix_out (h i hi) τ (z i)) σ

theorem load_mix_in (h : ∀ i ∈ T, i ∈ S) (z : Site → F × C) (σ : Ω) : load (mix P Q S) z T σ =
    load P (Prod.fst ∘ z) T σ + T.card*Real.log (Fintype.card C:ℝ)⁻¹ := by
  have h₂ : (0:ℝ) < Fintype.card C := by exact_mod_cast Fintype.card_pos
  exact load_scale Prod.fst _ (by positivity) z (fun i hi τ => (mix_in (h i hi) τ (z i)).trans (mul_comm _ _)) σ

/-- The cells before v in the lexicographic order. -/
def earlier (v : Site) : Set Site := {w | toLex w < toLex v}

/-- The exchange of the letter of the cell v, seen from outside T. -/
def swapAt (P : Sensor F o L) (Q : Sensor C o L) (T : Finset Site) (v : Site) (z : Site → F × C) (σ : Ω) : ℝ :=
  load (mix P Q (earlier v)) z T σ - load (mix P Q (insert v (earlier v))) z T σ

/-- The two logarithmic integrals differ by the exchanges of all cells. -/
theorem swap_sum (P : Sensor F o L) (Q : Sensor C o L) (T : Finset Site) (z : Site → F × C) (σ : Ω) :
    load (mix P Q ∅) z T σ - load (mix P Q (T : Set Site)) z T σ = ∑ v ∈ T, swapAt P Q T v z σ := by
  suffices h : ∀ (n : ℕ) (U : Finset Site), U.card = n → U ⊆ T →
      (∀ v ∈ U, ∀ w ∈ T, toLex w < toLex v → w ∈ U) →
      load (mix P Q ∅) z T σ - load (mix P Q (U : Set Site)) z T σ = ∑ v ∈ U, swapAt P Q T v z σ from
    h _ T rfl subset_rfl fun _ _ w hw _ => hw
  intro n
  induction n with
  | zero =>
    intro U hU _ _
    rw [card_eq_zero.mp hU]
    simp
  | succ n ih =>
    intro U hU hUT hlow
    obtain ⟨v,hv,hmax⟩ := exists_max_image U (fun w => toLex w) (card_pos.mp (by omega))
    have hprev : ∀ i ∈ T, i ∈ earlier v ↔ i ∈ ((U.erase v : Finset Site) : Set Site) := by
      intro i hi
      constructor
      · intro h
        refine mem_coe.mpr (mem_erase.mpr ⟨fun he => ?_,hlow v hv i hi h⟩)
        rw [he] at h
        exact lt_irrefl _ (show toLex v < toLex v from h)
      · intro h
        obtain ⟨hne,hiU⟩ := mem_erase.mp (mem_coe.mp h)
        exact lt_of_le_of_ne (hmax i hiU) fun he => hne (toLex.injective he)
    have hnext : ∀ i ∈ T, i ∈ insert v (earlier v) ↔ i ∈ (U : Set Site) := by
      intro i hi
      rw [Set.mem_insert_iff,hprev i hi,mem_coe,mem_coe,mem_erase]
      constructor
      · rintro (rfl | h)
        · exact hv
        · exact h.2
      · intro h
        by_cases he : i = v
        · exact .inl he
        · exact .inr ⟨he,h⟩
    have h := ih (U.erase v) (by rw [card_erase_of_mem hv,hU]; rfl) ((erase_subset _ _).trans hUT)
      fun a ha w hw hlt => by
        obtain ⟨_,haU⟩ := mem_erase.mp ha
        refine mem_erase.mpr ⟨fun he => ?_,hlow a haU w hw hlt⟩
        rw [he] at hlt
        exact absurd (hmax a haU) (not_le.mpr hlt)
    rw [← add_sum_erase U _ hv,← h,swapAt,load_mix_congr hprev,load_mix_congr hnext]
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Tier
end
