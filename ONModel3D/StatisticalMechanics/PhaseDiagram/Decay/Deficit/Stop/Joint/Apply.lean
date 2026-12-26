module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Joint.Fence
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Joint.Threshold

/-! Using the pieces of the cap at the common stop, positive/controller.md (4). Earlier
and later tests need only be checked within their own intervals of steps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint

open MeasureTheory Finset Report Ladder
open Schatten (clock live)
open scoped Classical

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {R L K : ℕ} {A s w : ℝ} {P : Protocol ↥(slab s w R) K} {I : Type}
  {g : ℕ → Record K → SpinConfiguration N → ℝ}
  {𝒯 : Test i j ν R L (lastOrder A R) A P I}

/-- The centers used by the cap. -/
def center {S : Finset Site} (P' : Protocol ↥S K)
    (q : ↥S → SpinConfiguration N → ℝ) (μ : Measure (SpinConfiguration N))
    (G : Record K → SpinConfiguration N → ℝ) (k : ℕ) (ξ : Record K) :
    (SpinConfiguration N → ℝ) → ℝ := denseMean P' q μ k ξ (P'.ahead q k G ξ)

/-- The cap on the whole of one segment controls all its prefixes. -/
theorem Pieces.prefix {S : Finset Site} {P : Protocol ↥S K} {J : ℕ}
    {𝒯 : Test i j ν R L J A P I} {D cost budget v : ℝ} (hc : Pieces 𝒯 D cost budget)
    (hN : 2 ≤ N.val) (hij : i ≠ j)
    (h : Keeping P (signal i j _) 𝒯.pass g) (hq : Regular (signal i j S) ν.toMeasure)
    (hg : (P.total (signal i j _) ν.toMeasure fun ξ σ => 1 - g K ξ σ) ≤ cost)
    (hv : ∀ r, L ≤ r → r ≤ J → (r:ℝ) ^ (-0.03:ℝ) ≤ v) (hv1 : v ≤ 1) :
    ∃ bad : Record K → ℝ, (∀ ξ, bad ξ = 0 ∨ bad ξ = 1) ∧
      P.mean (signal i j _) ν.toMeasure bad ≤ budget ∧
      ∀ ξ, bad ξ = 0 → ∀ k : ℕ, (∀ b, ∀ l ≤ min k ((𝒯.stop b).val+1), (𝒯.start b).val ≤ l →
        1/2 ≤ P.cond (signal i j _) ν.toMeasure l (g K) ξ ∧
        LowSmall (center P (signal i j S) ν.toMeasure (g K) l ξ) (scaled i j ν R S)
          (𝒯.mirror b) R (𝒯.order b) A) → Fence 𝒯 h hq D v k ξ := by
  obtain ⟨piece,bad,-,-,hp,hbad,hcost,hb⟩ := hc g h hg (fun _ => v)
    fun b => ⟨hv _ (𝒯.range b).1 (𝒯.range b).2,hv1⟩
  refine ⟨bad,hbad,hcost,fun ξ hξ k hl b e t u hu hu' => ?_⟩
  have hW (l) : piece b l ξ < pieces D (𝒯.order b) :=
    Nat.lt_succ_of_le (Nat.le_floor (hp b l ξ))
  let q := signal i j S
  let Q := scaled i j ν R S
  let good (l : ℕ) := 1/2 ≤ P.cond q ν.toMeasure l (g K) ξ ∧
    LowSmall (center P q ν.toMeasure (g K) l ξ) Q (𝒯.mirror b) R (𝒯.order b) A
  refine shelter_of_cap (i := i) (j := j) (ν := ν) (L := L) (R := R) (r := 𝒯.order b)
    (A := A) (v := v) (p := 𝒯.mirror b) (e := e) (J' := band S t u R)
    (start := 𝒯.start b) (stop := 𝒯.stop b) (piece := fun l => piece b l ξ)
    (W := pieces D (𝒯.order b)) (k := min k ((𝒯.stop b).val + 1))
    (β := (𝒯.order b : ℝ) ^ (-(0.03 * (𝒯.order b : ℝ))) * u ^ (1/1000 : ℝ))
    h hq rfl hN hij b 𝒯.indicator (test_measurable 𝒯) hW ξ good
    (fun _ hl => hl.1) ?_ (hl b)
  intro z
  obtain ⟨h₁,h₂⟩ := hb ξ hξ b e t u hu hu' z
  refine ⟨h₁,?_⟩
  refine le_trans (le_of_eq ?_) h₂
  refine congrArg (fun M => Schatten.norm (7/2) M ^ (1/2 : ℝ)) ?_
  refine sum_congr rfl fun l _ => ?_
  exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

/-- Each test can spend its polynomially many pieces. The price does not depend on
the number of phase subdivisions. -/
theorem Pieces.fence {D cost budget δ v : ℝ} (hc : Pieces 𝒯 D cost budget)
    (hN : 2 ≤ N.val) (hij : i ≠ j) (hR : 0 < R) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hA : 4 + 402/δ ≤ A) (hL : 10 ≤ L) (hL' : (2:ℝ) ^ (A+1) ≤ L)
    (h : Keeping P (signal i j _) 𝒯.pass g) (hq : Regular (signal i j (slab s w R)) ν.toMeasure)
    (hg : (P.total (signal i j _) ν.toMeasure fun ξ σ => 1 - g K ξ σ) ≤ cost)
    (hv : ∀ r, L ≤ r → r ≤ lastOrder A R → (r:ℝ) ^ (-0.03:ℝ) ≤ v) (hv1 : v ≤ 1) :
    ∃ bad : Record K → ℝ, (∀ ξ, bad ξ = 0 ∨ bad ξ = 1) ∧
      P.mean (signal i j _) ν.toMeasure bad ≤ budget ∧
      ∀ ξ, bad ξ = 0 → ∀ k : ℕ, (∀ l ≤ k, 1/2 ≤ P.cond (signal i j _) ν.toMeasure l (g K) ξ ∧
        Current P l (center P (signal i j _) ν.toMeasure (g K) l ξ) (scaled i j ν R (slab s w R)) δ) →
        Fence 𝒯 h hq D v k ξ := by
  obtain ⟨bad,hbad,hcost,hs⟩ := hc.prefix hN hij h hq hg hv hv1
  refine ⟨bad,hbad,hcost,fun ξ hξ k hl => hs ξ hξ k fun b => ?_⟩
  intro l hl' _
  have h₁ := hl l (hl'.trans (min_le_left _ _))
  have h₂ := (𝒯.range b).1
  have h₃ : (2:ℝ)^(A+1) ≤ 𝒯.order b := hL'.trans (Nat.cast_le.mpr h₂)
  refine ⟨h₁.1,h₁.2.low hδ hδ' hA hR (hL.trans h₂) h₃ (𝒯.range b).2 ?_⟩
  intro i hi
  exact 𝒯.behind b i (Nat.le_of_lt_succ (hi.trans_le (hl'.trans (min_le_right _ _))))

/-- Once the interior checks include the current low orders, the cap can be used as the
shelter test in the joint stop without any additional loss. -/
theorem joint_fence {D cost budget δ v z : ℝ} (hc : Pieces 𝒯 D cost budget)
    (hN : 2 ≤ N.val) (hij : i ≠ j) (hR : 0 < R) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hA : 4 + 402/δ ≤ A) (hL : 10 ≤ L) (hL' : (2:ℝ) ^ (A+1) ≤ L)
    (h : Keeping P (signal i j _) 𝒯.pass g) (hq : Regular (signal i j (slab s w R)) ν.toMeasure)
    (hg : (P.total (signal i j _) ν.toMeasure fun ξ σ => 1 - g K ξ σ) ≤ cost)
    (hv : ∀ r, L ≤ r → r ≤ lastOrder A R → (r:ℝ) ^ (-0.03:ℝ) ≤ v) (hv1 : v ≤ 1)
    {inner : ℕ → Record K → Prop} (hi : ∀ k, Known k (inner k))
    (hl : ∀ k < K, ∀ ξ, inner k ξ → Current P k (center P (signal i j _) ν.toMeasure
      (g K) k ξ) (scaled i j ν R (slab s w R)) δ)
    (b : Guard P (signal i j _) ν.toMeasure (g K) z
      (allow P (signal i j _) ν.toMeasure (g K) z inner (Fence 𝒯 h hq D v)))
    {ι : Type} [Fintype ι] (W : Threshold ι K)
    (ht : ∀ ξ, ¬ inner ((b.system h hq).time ξ) ξ → ∃ i, W.level i ≤ W.X i ξ)
    {ε : ℝ} (hε : ε < 1) (himp : W.Improves (b.system h hq).chance.tree ε) :
    let act := allow P (signal i j _) ν.toMeasure (g K) z inner (Fence 𝒯 h hq D v)
    P.mean (signal i j _) ν.toMeasure (fun ξ => if ∀ k < K, live act k ξ then 0 else 1) ≤
      (8 + 2/z) * cost + budget + 2 * W.cost ε := by
  obtain ⟨bad,hbad,hcost,hs⟩ := hc.fence hN hij hR hδ hδ' hA hL hL' h hq hg hv hv1
  refine (joint_stop h hq hi b hbad ?_ W ht hε himp).trans (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left hg (by have := b.pos; positivity)) hcost) le_rfl)
  intro ξ hξ k hk hprev
  exact hs ξ hξ k fun l hle => ⟨le_trans (by norm_num) (hprev l hle).1.1,
    hl l (hle.trans_lt hk) ξ (hprev l hle).2⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint
end
