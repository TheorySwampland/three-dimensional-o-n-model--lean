module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Cluster.Expand
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Lattice

/-! Sum the assembled forests after inserting the source. A single
factor for the observed source wall is absorbed into the per-label cost
only for nonempty orders. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Cluster

open MeasureTheory StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open Thermal.Dose.Cumulant (branch branch_pos leftover paste sum_complete corrected mark
  Low near_exists group_exists_packed mem_choices)
open Thermal.Dose.Induction (fee fee_pos)
open Thermal.Dose.Forest (Radius roots parents)
open Wall.Prediction (Pin Local front)

variable {I : Type} [Fintype I] [DecidableEq I] {B K n J k : ℕ} {T : ℕ → ℝ}
  {p : Pair} {X : Observable} {x : I → LatticeBond} {a C H U D E A η M : ℝ}

def totalCost (k : ℕ) (η a C M D E : ℝ) : ℝ :=
  max 1 (C * M) * max (E * mark 1 a η) (fee k η a D)

theorem totalCost_pos (hD : 1 ≤ D) : 0 < totalCost k η a C M D E :=
  mul_pos (zero_lt_one.trans_le (le_max_left ..))
    ((fee_pos _ _ _ (zero_lt_one.trans_le hD)).trans_le (le_max_right ..))

theorem positive_order [Nonempty I] (h : Geometry p B K n)
    (hx : ∀ i, x i ∈ bonds B K n) (hX : Local X (front B K n) M)
    (hJ : 0 < J) (ha : 0 ≤ a) (hC : 0 < C) (hp : Pin C)
    (hD : 1 ≤ D) (hc : C * H ≤ D) (hu : U ≤ D) (hE : 0 ≤ E)
    (hlow : Low (XY.freeState betaChi) T 1 n J a E)
    (hl : Thermal.Dose.Prediction.Local (XY.freeState betaChi) T 1 n J k a H)
    (hs : Thermal.Dose.Prediction.Single (XY.freeState betaChi) T 1 n J a U)
    (hk : 0 < k) (hA : 1 ≤ A) (hb : 64 * (k : ℝ) ≤ A)
    (hη : 0 < η) (ht : (A+2)^(2*J) * η < 1)
    (h₁ : η ≤ Ring.width B K) (h₂ : A * (A+2)^J * η ≤ Ring.width B K) :
    ∃ r : I → ℝ, Radius n J x r ∧
      |∫ σ, corrected (XY.freeState betaChi) T 1 n J x Finset.univ σ * X σ ∂vacuum| ≤
        totalCost k η a C M D E ^ Fintype.card I * ∑ s ∈ roots I J, ∑ q ∈ parents s,
          Thermal.Dose.Forest.weight n a s q x r := by
  let L := max 1 (C * M)
  let P := max (E * mark 1 a η) (fee k η a D)
  have hL : 1 ≤ L := le_max_left ..
  have hL' : 0 < L := zero_lt_one.trans_le hL
  have hE' : 0 ≤ E * mark 1 a η := mul_nonneg hE (Real.exp_pos _).le
  have hn : 0 < n := lt_of_lt_of_le (by decide) h.fits.outer_steps
  obtain ⟨r,hr⟩ := near_exists (Nat.cast_pos.mpr hn) hJ x
  obtain ⟨g,hg,hd⟩ := group_exists_packed hr hJ hA hη ht
  refine ⟨r,hr.1,?_⟩
  rw [expansion g]
  refine sum_complete (pow_nonneg (totalCost_pos hD).le _) hg.1 _ fun q hq => ?_
  have hv := mem_choices.mp hq
  have hf := fee_pos k η a (zero_lt_one.trans_le hD)
  have hy : ∃ v : Finset I → Thermal.Dose.Cumulant.Tree I,
      (∀ A ∈ leftover g q.1, (v A).Fits A) ∧
      |part T n J X x g q.1 / L| ≤
        ∏ A ∈ leftover g q.1, fee k η a D ^ A.card * branch n a x r (v A) A := by
    obtain ⟨v,hv,hv'⟩ := factor h hx hX ha hC hp hD hc hu hl hs hk hA hb hη h₁ h₂ hr hg hd q.1
    refine ⟨v,hv,?_⟩
    rw [abs_div, abs_of_pos hL', div_le_iff₀' hL']
    exact hv'.trans (mul_le_mul_of_nonneg_right (le_max_right ..)
      (Finset.prod_nonneg fun _ _ => mul_nonneg (pow_nonneg hf.le _) (branch_pos ..).le))
  obtain ⟨u,ht',hu'⟩ := paste (q := q) (F := fun P =>
    -Thermal.Dose.Cumulant.block (XY.freeState betaChi) T 1 n x P)
    hE' hf.le (fun R hR => hlow.crossing hn ha hE hη hr hg (hv R hR).2.2 (hv R hR).2.1) hy
  refine ⟨u,ht',?_⟩
  rw [← mul_div_assoc, abs_div, abs_of_pos hL', div_le_iff₀' hL', ← mul_assoc] at hu'
  refine hu'.trans (mul_le_mul_of_nonneg_right ?_
    (Finset.prod_nonneg fun _ _ => (branch_pos ..).le))
  rw [totalCost, mul_pow]
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ hL Fintype.card_pos.ne')
    (pow_nonneg (show 0 ≤ P from hE'.trans (le_max_left ..)) _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Cluster
