module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned.Known.Mixed
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Border
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Bound
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Vector
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The change of the far ends of a corner combination and the sum over a
block of cells, with moments whose growth in the order is known. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact

open Finset Function MeasureTheory StatisticalMechanics NonGaussian
open Pinned (Grows)
open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω}

/-- The k-th root of the growth (B k)^(B k). -/
@[expose] def rate (B : ℕ) (k : ℕ) : ℝ := ((B*k : ℕ):ℝ)^B

private theorem root_grows {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}
    (hf : AEStronglyMeasurable f μ) {k B : ℕ} (hk : 1 ≤ k)
    (h : (∫ x, |f x|^k ∂μ) ≤ ((B*k : ℕ):ℝ)^(B*k)) : lpNorm f k μ ≤ rate B k := by
  refine (pow_le_pow_iff_left₀ lpNorm_nonneg (by unfold rate; positivity) (show k ≠ 0 by omega)).mp ?_
  rw [lpNorm_power hf hk,rate,← pow_mul]
  exact h

theorem across_rate (hν : IsFreeBoundaryState betaChi ν) (K : ℕ) : ∃ B : ℕ, 1 ≤ B ∧
    ∀ (a b : Site) (j : Fin 3) (c d : ℤ) (g S : ℕ), 2 ≤ g → c + g ≤ d → d ≤ b j → S ≤ K*g →
      (∀ i, b i - a i ≤ S) → Tame ν.toMeasure (rate B) (across a b j c d) := by
  obtain ⟨B',hB',hC⟩ := Pinned.mixed_grows hν (2*K)
  refine ⟨B',hB',?_⟩
  intro a b j c d g S hg hcd hd hS hs
  obtain ⟨B,hB⟩ := mixed_bounded (cuboid a b) ((cuboid a b).filter fun x => x j ≤ c)
    ((cuboid a b).filter fun x => d ≤ x j)
  refine ⟨measurable_mixed ..,⟨B,hB⟩,fun k hk => ?_⟩
  refine root_grows (measurable_mixed ..).aestronglyMeasurable hk (hC a b (update b j (c-S)) _ _ S (g-1) (by omega) ?_ (filter_subset _ _) (filter_subset _ _)
    (fun x hx => ?_) (Finset.disjoint_left.mpr fun x hx hn => ?_) k hk)
  · have : K*g ≤ 2*K*(g-1) := by
      have : g ≤ 2*(g-1) := by omega
      calc
        K*g ≤ K*(2*(g-1)) := Nat.mul_le_mul_left K this
        _ = _ := by ring
    omega
  · obtain ⟨hx,hj⟩ := mem_filter.mp hx
    rw [cuboid,Fintype.mem_piFinset] at hx
    rw [Stress.Fixed.Construction.Mesh.Root.Block.mem_move_box,← Critical.mem_box_norm,
      box_mem_iff]
    intro i
    have h₁ := mem_Ioo.mp (hx i)
    have h₂ := hs i
    rw [Pi.sub_apply]
    by_cases hi : i = j
    · subst i
      rw [update_self]
      omega
    · rw [update_of_ne hi]
      omega
  · obtain ⟨hx,hj⟩ := mem_filter.mp hx
    rw [Stress.Fixed.Construction.Mesh.Root.Block.mem_move_box,← Critical.mem_box_norm,
      box_mem_iff] at hn
    have h₁ := (hn j).2
    rw [Pi.sub_apply,update_self] at h₁
    omega

theorem beyond_rate {C : ℕ → ℝ} (hC : ∀ k, 0 ≤ C k) {K : ℕ}
    (hx : ∀ (a b : Site) (j : Fin 3) (c d : ℤ) (g S : ℕ), 2 ≤ g → c + g ≤ d → d ≤ b j → S ≤ K*g →
      (∀ i, b i - a i ≤ S) → Tame ν.toMeasure C (across a b j c d)) :
    ∀ (e : Fin 3 → Bool) (l r t t' : Site) (g S : ℕ), 2 ≤ g → S ≤ K*g → Beyond e l r t g S →
      Beyond e l r t' g S → Tame ν.toMeasure (fun k => 8*C k+8*C k+8*C k)
        fun σ => wedge e l r t σ - wedge e l r t' σ := by
  intro e l r t t' g S hg hS h h'
  have hone (s : Site) (j : Fin 3) (b : ℤ) (hs : Beyond e l r s g S)
      (hs' : Beyond e l r (update s j b) g S) :
      Tame ν.toMeasure (fun k => 8 * C k) fun σ => wedge e l r s σ - wedge e l r (update s j b) σ := by
    by_cases hb : if e j then b ≤ s j else s j ≤ b
    · exact tame_nearer hC hg hS hx hs hs' hb
    · have hu : update (update s j b) j (s j) = s := by rw [update_idem,update_eq_self]
      have hh := tame_nearer hC hg hS hx (j := j) (b := s j) hs' (by rwa [hu]) (by
        rw [update_self]
        cases he : e j <;> simp only [he,Bool.false_eq_true,ite_false,ite_true] at hb ⊢ <;> omega)
      rw [hu] at hh
      simpa only [neg_one_mul,neg_sub,abs_neg,abs_one,one_mul] using hh.mul (-1)
  let t₁ := update t 0 (t' 0)
  let t₂ := update t₁ 1 (t' 1)
  have he : update t₂ 2 (t' 2) = t' := by
    funext j
    fin_cases j <;> simp [t₂,t₁]
  have h₁ : Beyond e l r t₁ g S := h.mix h' fun j => by fin_cases j <;> simp [t₁]
  have h₂ : Beyond e l r t₂ g S := h.mix h' fun j => by fin_cases j <;> simp [t₂,t₁]
  have a₁ := hone t 0 (t' 0) h h₁
  have a₂ := hone t₁ 1 (t' 1) h₁ h₂
  have a₃ := hone t₂ 2 (t' 2) h₂ (by rwa [he])
  rw [he] at a₃
  have ha := (a₁.add a₂).add a₃
  convert ha using 2
  ring

theorem block_rate {C : ℕ → ℝ} (hC : ∀ k, 0 ≤ C k) {K : ℕ}
    (hx : ∀ (e : Fin 3 → Bool) (l r t t' : Site) (g S : ℕ), 2 ≤ g → S ≤ (K+2)*g → Beyond e l r t g S →
      Beyond e l r t' g S → Tame ν.toMeasure C fun σ => wedge e l r t σ - wedge e l r t' σ) :
    ∀ (e : Fin 3 → Bool) (s S : ℕ) (o a b t : Site), 2 ≤ s → S ≤ K*s → (∀ j, a j ≤ b j) →
      Beyond e (node s o a) (node s o fun j => b j + 1) t s S →
      Tame ν.toMeasure (fun k => (K:ℝ)^3*C k) fun σ => ∑ u ∈ cells a b, corner s e (node s o u) σ -
        wedge e (node s o a) (node s o fun j => b j + 1) t σ := by
  intro e s S o a b t hs hS hab ht
  have he (σ : Ω) : ∑ u ∈ cells a b, corner s e (node s o u) σ -
      wedge e (node s o a) (node s o fun j => b j + 1) t σ = ∑ u ∈ cells a b, 1 *
        (wedge e (node s o u) (fun j => node s o u j + s) (reach s e (node s o u)) σ -
          wedge e (node s o u) (fun j => node s o u j + s) t σ) := by
    rw [← wedge_grid e s o t (fun j => by have := hab j; omega),← sum_sub_distrib]
    exact sum_congr rfl fun u _ => by rw [corner_wedge,one_mul]
  simp only [he]
  have hK (j : Fin 3) : b j - a j + 1 ≤ K := by
    have h₁ : s*(b j - a j + 1) ≤ (K:ℤ)*s := by
      have h := (ht j).2
      have h₂ : (S:ℤ) ≤ K*s := by exact_mod_cast hS
      cases hj : e j <;> simp only [hj,node,Bool.false_eq_true,ite_false,ite_true] at h <;>
        nlinarith only [h.1,h.2,h₂]
    have hs' : (0:ℤ) < s := by omega
    nlinarith only [h₁,hs']
  refine Tame.sum _ hC ?_ fun u hu => hx e _ _ _ _ s (max S (2*s)) hs ?_ ?_ ?_
  · simp only [abs_one,sum_const,nsmul_eq_mul,mul_one]
    have hc : (cells a b).card ≤ K^3 := by
      rw [cells,Fintype.card_piFinset]
      refine (prod_le_prod fun i _ => ?_).trans_eq (by rw [prod_const,card_univ,Fintype.card_fin])
      rw [Int.card_Icc]
      have := hK i
      omega
    exact_mod_cast hc
  · have : (K+2)*s = K*s+2*s := by ring
    omega
  · intro j
    dsimp only
    refine ⟨by omega,?_⟩
    have : ((2*s:ℕ):ℤ) ≤ ((max S (2*s):ℕ):ℤ) := by exact_mod_cast le_max_right _ _
    cases hj : e j <;> simp only [reach,hj,Bool.false_eq_true,ite_false,ite_true] <;> omega
  · intro j
    dsimp only
    refine ⟨by omega,?_⟩
    have hu' := mem_cells.mp hu j
    have h := (ht j).2
    have h₁ : (s:ℤ)*a j ≤ s*u j := mul_le_mul_of_nonneg_left hu'.1 (by omega)
    have h₂ : (s:ℤ)*u j ≤ s*b j := mul_le_mul_of_nonneg_left hu'.2 (by omega)
    have h₃ : ((S:ℕ):ℤ) ≤ ((max S (2*s):ℕ):ℤ) := by exact_mod_cast le_max_left _ _
    cases hj : e j <;> simp only [node,hj,Bool.false_eq_true,ite_false,ite_true,mul_add,mul_one]
      at h ⊢ <;> omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact
end
