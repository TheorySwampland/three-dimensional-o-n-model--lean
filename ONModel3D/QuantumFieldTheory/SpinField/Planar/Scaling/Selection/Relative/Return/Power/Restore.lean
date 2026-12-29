module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Place.Replaced
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The relative restoration charge on an actual plan with a
prescribed small-information cutoff. The contraction is unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Power.Restoration

open Filter Finset StatisticalMechanics MeasureTheory UniqueCFT.Entropy NonGaussian
open Equator.Window Equator.Window.Ramp
open Budget.Plan Budget.Plan.Scale Budget.Plan.Grid
open Budget.Trial.Magnetic (old fresh localH old_fresh)
open LayerBridge.Surface (InRegion)
open scoped ENNReal

section

variable {ν : State} {R : ℕ} {N B K J κ : ℝ} (t : Grid ν R N)
    {U : Finset Site} {c : Site} {e : ℕ → ℝ} {G : t.Ω U → ℕ → Set (t.Stops U)}

private theorem normalize_ratio {k : ℕ} (hj : 1/N^k ≤ J) (hB : 0 ≤ B)
    (he : ∀ i < t.f, e i ≤ B / N^(k+9) +
      B * whiteCost ν R t.r N t.α (step t.J) K (t.height i) *
        (N^(tolerance t.α/4) * J + 1/N^(k+2))) (i : ℕ) (hi : i < t.f) :
    e i / (N^(tolerance t.α/4) * J) ≤ B / N^4 +
      B * whiteCost ν R t.r N t.α (step t.J) K (t.height i) * (1+1) := by
  have hn := t.size.base
  have hj₀ : 0 < J := lt_of_lt_of_le (by positivity) hj
  have ht := hj.trans (le_mul_of_one_le_left hj₀.le t.shell_unit)
  rw [div_le_iff₀ (by positivity),add_mul]
  refine (he i hi).trans (add_le_add ?_ ?_)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (by positivity))
    rw [show B / N^4 * (1 / N^k) = B/N^(k+4) by rw [pow_add]; field_simp]
    exact div_le_div_of_nonneg_left hB (by positivity)
      (pow_le_pow_right₀ t.size.one (by omega))
  · rw [mul_assoc _ (1+1),add_mul,one_mul]
    exact mul_le_mul_of_nonneg_left
      (add_le_add le_rfl ((one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ t.size.one (Nat.le_add_right k 2))).trans ht))
      (mul_nonneg hB (t.whiteCost_nonneg K i))

theorem spend_ratio {k : ℕ} (hu : U ⊆ move c (box (2*R))) (hn : 343 ≤ N) (hj : 1/N^k ≤ J)
    (hk : 1 ≤ K) (hr : K * N^t.σ ≤ t.r) (hB : 0 ≤ B)
    (he : ∀ i < t.f, e i ≤ B / N^(k+9) +
      B * whiteCost ν R t.r N t.α (step t.J) K (t.height i) *
        (N^(tolerance t.α/4) * J + 1/N^(k+2)))
    (hfail : t.failure U G ≤ N^(-tolerance t.α))
    (hκ : 4 * κ ≤ tolerance t.α)
    (hroom : 4 * spendConstant t.C K B t.J ≤ N^(tolerance t.α/2)) :
    (t.failure U G + 343*N^(-epsilon t.α)) * J + t.spend U e ≤ N^(-κ) * J / 2 := by
  have hN := t.size.base
  have hJ : 0 < J := lt_of_lt_of_le (by positivity) hj
  let D := N^(tolerance t.α/4) * J
  have hD : 0 < D := by unfold D; positivity
  have h₀ : 0 ≤ t.failure U G := integral_nonneg fun _ =>
    sum_nonneg fun _ _ => measureReal_nonneg
  have hs := t.spend_paid (e := fun i => e i / D) hu hn zero_le_one hk hr hB
    (normalize_ratio t hj hB he) hfail le_rfl
    (by linarith : 4 * (tolerance t.α/4) ≤ tolerance t.α) hroom
  have hd := mul_le_mul_of_nonneg_right hs hD.le
  rw [add_mul,mul_one,show t.spend U (fun i => e i / D) * D = t.spend U e by
    unfold spend
    rw [sum_mul]
    exact sum_congr rfl fun i _ => by dsimp only; rw [mul_assoc,div_mul_cancel₀ _ hD.ne']] at hd
  refine (add_le_add (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left hJ.le t.shell_unit) (by positivity)) le_rfl).trans (hd.trans ?_)
  rw [show 1 / (N^(tolerance t.α/4))^2 * (1+1) / 4 * D =
    N^(-(tolerance t.α/4)) * J / 2 by
      unfold D
      rw [Real.rpow_neg hN.le]
      field_simp
      ring]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le t.size.one (by linarith only [hκ])) hJ.le) zero_le_two

end

section

variable {ν μ : State} {R : ℕ} {N X κ : ℝ} (t : Grid ν R N)
    {S V J P : Finset Site} {D : Finset Label} {Y : Panel} {c : Site}

def Replaced (k : ℕ) (U : Finset Site) (μ : State) (X : ℝ) (V P : Finset Site)
    (D : Finset Label) (Y : Panel) (W : Finset Site) (κ : ℝ) : Prop :=
  (∫⁻ ω, ENNReal.ofReal (cmi (Shell.H μ X V) (truth P) (D ∪ Y.read) (truth (t.A U ω)))
    ∂(t.law U).toMeasure) ≤ t.magnetic U μ X V P (D ∪ Y.read) +
      ENNReal.ofReal (N^(-κ) * cmi (Shell.H μ X V) (truth P) D (truth W) + 1/N^k)

variable (g : Gap c R S) {e : ℕ → ℝ} {F : ℝ}

theorem replacement {k : ℕ} (hμ : ResamplesWindow betaChi V μ) (hw : 1/g.width ≤ N^t.β)
    (hp : Disjoint P (t.W g J)) (hy : Y.support ⊆ t.W g J)
    (h : 1/N^k ≤ cmi (Shell.H μ X V) (truth P) D (truth (t.W g J)) →
      ∃ e : ℕ → ℝ, (∀ i < t.f, 0 ≤ e i) ∧
        (∀ ω : t.Ω (t.U g J), ∀ i < t.f, t.Local ω i (t.good ω i)
          (localH μ X V) (old (truth P)) (old (D ∪ Y.read)) (e i)) ∧
        (t.failure (t.U g J) (fun ω i => t.good ω i) + 343*N^(-epsilon t.α)) *
          cmi (Shell.H μ X V) (truth P) D (truth (t.W g J)) + t.spend (t.U g J) e ≤
          N^(-κ) * cmi (Shell.H μ X V) (truth P) D (truth (t.W g J))) :
    Replaced t k (t.U g J) μ X V P D Y (t.W g J) κ := by
  have hj : 0 ≤ cmi (Shell.H μ X V) (truth P) D (truth (t.W g J)) :=
    (Shell.submodular hμ X).cmi_nonneg_of_disjoint (truth_disjoint hp)
  have hn := t.size.base
  rcases le_total (1/N^k) (cmi (Shell.H μ X V) (truth P) D (truth (t.W g J))) with ht | ht
  · obtain ⟨e,he,hc,hf⟩ := h ht
    exact t.replace_le g hμ hw hp hy he hc (hf.trans (le_add_of_nonneg_right (by positivity)))
  unfold Replaced
  refine le_trans ?_ (le_add_self)
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (ht.trans (le_add_of_nonneg_left
    (mul_nonneg (by positivity : 0 ≤ N^(-κ)) hj))))
  refine le_trans (lintegral_mono (g := fun _ =>
    ENNReal.ofReal (cmi (Shell.H μ X V) (truth P) D (truth (t.W g J)))) ?_)
      (le_of_eq (by rw [lintegral_const,measure_univ,mul_one]))
  intro ω
  apply ENNReal.ofReal_le_ofReal
  have hb := (private_bound (X := X) (D := D) hμ hp hy
    (Budget.Trial.Magnetic.inside_truth.mpr (t.chosen g hw ω))).2
  rwa [Budget.Trial.Magnetic.local_cmi_old] at hb

end

section

variable {ν : State} {R : ℕ} {N X Z U₀ B F : ℝ} {U V W J P Λ : Finset Site}
    {Y₀ Y : Panel} {σ : SpinConfiguration 2} {t : Grid ν R N} {q : t.Visit U}

theorem relative {k : ℕ}
    (h : q.Withheld W (volumeLaw betaChi Λ 0 σ) X V J P Y₀ Y (B/N^k))
    (hF : 0 < F) (hprice : Bridge.Relative.Bound ν (tolerance t.α/4) (k+2) F)
    (p : t.Prepared U₀ B) (hc : 500*U₀*F*t.C ≤ B)
    (hμ : InRegion betaChi V (volumeLaw betaChi Λ 0 σ)) (hΛ : V ⊆ Λ)
    (hV : J ∪ W ∪ P ⊆ V) (hp : Disjoint P W)
    (hy₀ : Y₀.Fits V Z) (hy : Y.Fits W Z) (hy' : Disjoint Y₀.support W)
    (hx : 0 < X) (hz : 0 ≤ Z) (hu : 2*Z/X ≤ U₀ * whitePrice ν t.α R t.r) :
    let μ := volumeLaw betaChi Λ 0 σ
    let I := cmi (Shell.H μ X V) (truth P) (truth J ∪ Y₀.read) (truth W)
    q.Restored μ X V J P Y₀ Y (B/N^(k+9) +
      B * whiteCost ν R t.r N t.α (step t.J) 1024 (t.height q.i) *
        (N^(tolerance t.α/4) * I + 1/N^(k+2))) := by
  intro μ I
  have hN := t.size.base
  have hi : 0 ≤ I := (Shell.submodular (hμ V (Subset.refl _)).window X).cmi_nonneg_of_disjoint
    (truth_disjoint hp)
  have hj : J ⊆ V := subset_union_left.trans (subset_union_left.trans hV)
  have hw : W ⊆ V := subset_union_right.trans (subset_union_left.trans hV)
  have hcomparison := h.comparison
  rw [show (B/N^k)/N^9 = B/N^(k+9) by rw [pow_add]; field_simp] at hcomparison
  have he := Shell.Restore.relative t.resolution.growth.free hF hprice σ Y₀ Y hcomparison
    hμ hΛ hj hw (subset_union_right.trans hV) subset_union_left h.previous h.current
    h.magnetic hy₀ hy hy' hx hz t.size.one (p.reopen q.active hu) q.positive q.unit hp
    h.removed h.room h.generated h.clear
  have hz' : Z/X ≤ U₀ * whitePrice ν t.α R t.r :=
    (div_le_div_of_nonneg_right (le_mul_of_one_le_left hz one_le_two) hx.le).trans hu
  have hcost := p.withdraw_price q.active q.selected (T := q.cut) (Subset.refl _)
    (div_nonneg hz hx.le) hz' hF.le
  have hcost' : q.cut.card * (Z/X) * (F * (boxSum ν (t.reopen q.i) /
      ((t.reopen q.i : ℝ) + 1)^3)) ≤
      B * whiteCost ν R t.r N t.α (step t.J) 1024 (t.height q.i) := by
    refine hcost.trans (mul_le_mul_of_nonneg_right (le_trans ?_ hc) (t.whiteCost_nonneg 1024 q.i))
    linarith only [mul_nonneg (mul_nonneg p.nonneg hF.le) t.resolution.growth.constant_pos.le]
  exact he.weaken (add_le_add le_rfl (mul_le_mul_of_nonneg_right hcost' (by positivity)))

end

section

variable {ν : State} {R : ℕ} {N X Z U₀ B F κ : ℝ} {c : Site} {S V J P Λ : Finset Site}
    {Y₀ Y : Panel} (t : Grid ν R N) (g : Gap c R S)

theorem replaced_of_withheld {k : ℕ} (σ : SpinConfiguration 2) (hF : 0 < F)
    (hprice : Bridge.Relative.Bound ν (tolerance t.α/4) (k+2) F)
    (p : t.Prepared U₀ B) (hs : step t.J ≤ margin t.α / 16384)
    (hc : 500*U₀*F*t.C ≤ B) (hκ : 4*κ ≤ tolerance t.α)
    (hμ : InRegion betaChi V (volumeLaw betaChi Λ 0 σ)) (hΛ : V ⊆ Λ)
    (hw : 1/g.width ≤ N^t.β) (hV : J ∪ t.W g J ∪ P ⊆ V) (hp : Disjoint P (t.W g J))
    (hy₀ : Y₀.Fits V Z) (hy : Y.Fits (t.W g J) Z) (hy' : Disjoint Y₀.support (t.W g J))
    (hx : 0 < X) (hz : 0 ≤ Z) (hu : 2*Z/X ≤ U₀ * whitePrice ν t.α R t.r)
    (h : 1/N^k ≤ cmi (Shell.H (volumeLaw betaChi Λ 0 σ) X V)
      (truth P) (truth J ∪ Y₀.read) (truth (t.W g J)) →
        ∀ q : t.Visit (t.U g J), q.Withheld (t.W g J) (volumeLaw betaChi Λ 0 σ)
          X V J P Y₀ Y (B/N^k)) :
    Replaced t k (t.U g J) (volumeLaw betaChi Λ 0 σ) X V P (truth J ∪ Y₀.read) Y (t.W g J) κ := by
  let μ := volumeLaw betaChi Λ 0 σ
  let I := cmi (Shell.H μ X V) (truth P) (truth J ∪ Y₀.read) (truth (t.W g J))
  let e := fun i => B/N^(k+9) + B * whiteCost ν R t.r N t.α (step t.J) 1024 (t.height i) *
    (N^(tolerance t.α/4) * I + 1/N^(k+2))
  have hW : ResamplesWindow betaChi V μ := (hμ V (Subset.refl _)).window
  have h₀ : 0 ≤ I := (Shell.submodular hW X).cmi_nonneg_of_disjoint (truth_disjoint hp)
  have hB : 0 ≤ B := by
    have := p.nonneg
    have := t.resolution.growth.constant_pos
    refine le_trans ?_ hc
    positivity
  have hN := t.size.base
  have ht : t.U g J ⊆ move c (box (2*R)) := Budget.Geometry.core_cover g J t.w
  apply replacement t g hW hw hp hy.1
  intro hi
  refine ⟨e,fun i _ => ?_,t.local_of_visit hs p.room (fun q =>
    relative (h hi q) hF hprice p hc hμ hΛ hV hp hy₀ hy hy' hx hz hu),?_⟩
  · have := t.whiteCost_nonneg 1024 i
    unfold e
    positivity
  · exact (spend_ratio t (e := e) ht p.large hi (by norm_num) p.room hB
      (fun _ _ => le_rfl) (p.failure ht) hκ p.spend).trans
      (half_le_self (mul_nonneg (Real.rpow_nonneg hN.le _) h₀))

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Power.Restoration
end
