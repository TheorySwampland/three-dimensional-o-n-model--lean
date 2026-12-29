module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Mixed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Compare the mixed difference with letters and the same difference
of the spin system alone. Letters outside the region cancel, each
letter inside costs at most the logarithm of its lower bound. The cost
counts blocks, not lattice points. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier

open MeasureTheory StatisticalMechanics NonGaussian
open Stress.Fixed (IsBoundedObservable)
open Stress.Fixed.Construction.Mesh.Root
open Recovery.Letter (Sensor Word)
open Block (tile region index)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] {c : Site} {L N : ℕ} {P : Sensor A c L} {y : Word A N} {κ : ℝ}

private noncomputable def factor (P : Sensor A c L) (y : Word A N) (T : Finset Site) (b : Bool) (σ : Ω) : ℝ :=
  ∏ i : ↥(box N), if decide (i.val ∈ T) = b then (P.read σ i.val).mass (y i) else 1

private theorem factor_mul (T : Finset Site) (σ : Ω) :
    factor P y T false σ * factor P y T true σ = P.weight y σ := by
  change _ = ∏ i : ↥(box N), (P.read σ i.val).mass (y i)
  rw [factor,factor,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : i.val ∈ T <;> simp [h]

private theorem factor_measurable (T : Finset Site) (b : Bool) : Measurable (factor P y T b) := by
  refine Finset.measurable_prod _ fun i _ => ?_
  split
  · exact P.measurable i.val (y i)
  · exact measurable_const

private theorem factor_mem (hκ : 0 < κ) (hP : Floor P κ) (hκ' : κ ≤ 1) (T : Finset Site) (σ : Ω) :
    κ^T.card ≤ factor P y T true σ ∧ factor P y T true σ ≤ 1 := by
  have h₁ (i : ↥(box N)) := (P.read σ i.val).le_one (y i)
  have h₀ (i : ↥(box N)) := hP σ i.val (y i)
  constructor
  · have hs : (∏ i : ↥(box N), if decide (i.val ∈ T) = true then κ else 1) ≤ factor P y T true σ := by
      refine Finset.prod_le_prod₀ (fun i _ => ?_) fun i _ => ?_
      · split
        · exact hκ.le
        · exact zero_le_one
      · split
        · exact h₀ i
        · exact le_rfl
    refine le_trans ?_ hs
    rw [Finset.prod_ite,Finset.prod_const_one,mul_one,Finset.prod_const]
    refine pow_le_pow_of_le_one hκ.le hκ' ?_
    refine Finset.card_le_card_of_injOn Subtype.val (fun i hi => ?_) Subtype.val_injective.injOn
    simpa using hi
  · refine Finset.prod_le_one₀ (fun i _ => ?_) fun i _ => ?_
    · split
      · exact hκ.le.trans (h₀ i)
      · exact zero_le_one
    · split
      · exact h₁ i
      · exact le_rfl

theorem free_bounds (hκ : 0 < κ) (hP : Floor P κ) (hκ' : κ ≤ 1) (y : Word A N) (T : Finset Site) (σ : Ω) :
    let e := free P y T σ - logZ (region c L T) σ - ∑ i : ↥(box N), if i.val ∈ T then 0 else
      Real.log ((P.read σ i.val).mass (y i))
    T.card * Real.log κ ≤ e ∧ e ≤ 0 := by
  intro e
  let B := region c L T
  let w := factor P y T true
  let u := factor P y T false
  have hw (τ : Ω) := factor_mem (y := y) hκ hP hκ' T τ
  have hwb : IsBoundedObservable w := ⟨factor_measurable T true,1,fun τ => by
    rw [abs_of_nonneg ((pow_pos hκ _).le.trans (hw τ).1)]
    exact (hw τ).2⟩
  have hone : IsBoundedObservable (fun _ : Ω => (1:ℝ)) := ⟨measurable_const,1,fun _ => by norm_num⟩
  let Z := total B (fun _ => 1) σ
  have hZ : 0 < Z := total_pos hone (fun _ => one_pos) B σ
  have hlog : logZ B σ = Real.log Z := by
    unfold logZ Z total
    simp only [one_mul]
  have hu : ∀ σ τ : Ω, (∀ x ∉ B, σ x = τ x) → u σ = u τ := by
    intro σ τ h
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : i.val ∈ T
    · simp [hi]
    · simp only [hi,decide_false,ite_true]
      refine P.support i.val (y i) fun x hx => h x fun hB => hi ?_
      rw [← Block.mem_tile.mp hx]
      exact Block.mem_region.mp hB
  have hpart : part P y T σ = u σ * total B w σ := by
    rw [← total_pull hu]
    unfold part
    refine congrArg (fun F => total B F σ) (funext fun τ => ?_)
    exact (factor_mul T τ).symm
  have hint := integrable_total hwb B σ
  have hint' := integrable_total hone B σ
  have hwt (η : Pattern 2 B) : 0 < weight betaChi B (fun x => (σ x).val) η := Real.exp_pos _
  have hlo : κ^T.card * Z ≤ total B w σ := by
    unfold Z total
    rw [← integral_const_mul]
    refine integral_mono (hint'.const_mul _) hint fun η => ?_
    dsimp only
    rw [one_mul]
    exact mul_le_mul_of_nonneg_right (hw _).1 (hwt η).le
  have hhi : total B w σ ≤ Z := by
    unfold Z total
    exact integral_mono hint hint' fun η => mul_le_mul_of_nonneg_right (hw _).2 (hwt η).le
  have hw₀ : 0 < total B w σ := (mul_pos (pow_pos hκ _) hZ).trans_le hlo
  have hu₀ : 0 < u σ := Finset.prod_pos fun i _ => by
    split
    · exact (P.read σ i.val).positive (y i)
    · exact one_pos
  have hsum : Real.log (u σ) = ∑ i : ↥(box N), if i.val ∈ T then 0 else
      Real.log ((P.read σ i.val).mass (y i)) := by
    unfold u factor
    rw [Real.log_prod (fun i _ => by
      split
      · exact ((P.read σ i.val).positive (y i)).ne'
      · exact one_ne_zero)]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i.val ∈ T <;> simp [hi]
  have he : e = Real.log (total B w σ) - Real.log Z := by
    unfold e free
    rw [hpart,Real.log_mul hu₀.ne' hw₀.ne',hsum,hlog]
    ring
  rw [he]
  constructor
  · have h := Real.log_le_log (mul_pos (pow_pos hκ _) hZ) hlo
    rw [Real.log_mul (pow_pos hκ _).ne' hZ.ne',Real.log_pow] at h
    linarith only [h]
  · exact sub_nonpos.mpr (Real.log_le_log hw₀ hhi)

theorem region_sdiff (c : Site) (L : ℕ) (T K : Finset Site) :
    region c L (T \ K) = region c L T \ region c L K := by
  ext x
  simp only [Finset.mem_sdiff,Block.mem_region]

theorem region_union (c : Site) (L : ℕ) (T K : Finset Site) :
    region c L (T ∪ K) = region c L T ∪ region c L K := by
  ext x
  simp only [Finset.mem_union,Block.mem_region]

/-- The letters change a mixed difference by at most a constant per block. -/
theorem mixed_letters (hκ : 0 < κ) (hP : Floor P κ) (hκ' : κ ≤ 1) (y : Word A N)
    {T K J : Finset Site} (h : Disjoint K J) (σ : Ω) :
    |mixedFree P y T K J σ - mixed (region c L T) (region c L K) (region c L J) σ| ≤
      4 * (T.card * |Real.log κ|) := by
  let l (i : ↥(box N)) := Real.log ((P.read σ i.val).mass (y i))
  let s (S : Finset Site) := ∑ i : ↥(box N), if i.val ∈ S then 0 else l i
  let e (S : Finset Site) := free P y S σ - logZ (region c L S) σ - s S
  have hs : s T - s (T \ K) - s (T \ J) + s (T \ (K ∪ J)) = 0 := by
    unfold s
    rw [← Finset.sum_sub_distrib,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hd : ¬(i.val ∈ K ∧ i.val ∈ J) := fun hi => Finset.disjoint_left.mp h hi.1 hi.2
    simp only [Finset.mem_sdiff,Finset.mem_union]
    by_cases h₁ : i.val ∈ T <;> by_cases h₂ : i.val ∈ K <;> by_cases h₃ : i.val ∈ J <;>
      simp_all
  have hb {S : Finset Site} (hS : S ⊆ T) : |e S| ≤ T.card * |Real.log κ| := by
    obtain ⟨h₁,h₂⟩ := free_bounds hκ hP hκ' y S σ
    have hl : Real.log κ ≤ 0 := Real.log_nonpos hκ.le hκ'
    rw [abs_of_nonpos hl]
    have hc : (S.card:ℝ) ≤ T.card := Nat.cast_le.mpr (Finset.card_le_card hS)
    have hm := mul_le_mul_of_nonneg_right hc (neg_nonneg.mpr hl)
    refine abs_le.mpr ⟨?_,?_⟩
    · change _ ≤ e S at h₁
      linarith only [h₁,hm]
    · change e S ≤ 0 at h₂
      exact h₂.trans (mul_nonneg (Nat.cast_nonneg _) (neg_nonneg.mpr hl))
  have he : mixedFree P y T K J σ - mixed (region c L T) (region c L K) (region c L J) σ =
      e T - e (T \ K) - e (T \ J) + e (T \ (K ∪ J)) := by
    unfold mixedFree mixed
    rw [← region_sdiff,← region_sdiff,← region_union,← region_sdiff]
    unfold e
    linear_combination hs
  rw [he]
  have h₁ := abs_le.mp (hb (S := T) le_rfl)
  have h₂ := abs_le.mp (hb (S := T \ K) Finset.sdiff_subset)
  have h₃ := abs_le.mp (hb (S := T \ J) Finset.sdiff_subset)
  have h₄ := abs_le.mp (hb (S := T \ (K ∪ J)) Finset.sdiff_subset)
  exact abs_le.mpr ⟨by linarith only [h₁.1,h₂.2,h₃.2,h₄.1],by linarith only [h₁.2,h₂.1,h₃.1,h₄.2]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier
