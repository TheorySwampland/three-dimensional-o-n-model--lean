module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe.General
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe.Scale
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Edge

/-! Removing the factors of the negative legs leaves a cost determined
by the two lengths. The pair estimate retains its single bare link.
For separated triples all three links are bounded at the cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe.Estimate

open Filter
open scoped Classical
open Collision.Ring (Stack Range Screen ScreenAt probeCost link factor)
open Collision.Projection (probeSites unit)
open Collision.Evolution (Budget BudgetAt)
open Replica.Free (Legs)
open NonGaussian.Harmonic.Spatial (point)

variable {ν : State} {z : UnitFn} {Γ : Ring.Gauge} {Δ T R r c η : ℝ} {W : Peak.Windows}
  {k n : ℕ} {P N : Legs} {b : Site → ℝ}

def legCost (T : ℝ) (k : ℕ) :=
  let d := 2*(k+2) + 2*(k+2)
  Real.exp (4 * Replica.Layer.cap T ^ 2) * Replica.Probe.fee d *
    Replica.Layer.growth (Replica.Layer.cap T) ^ d * 32 ^ d

def pairCost (T Δ : ℝ) (W : Peak.Windows) (k : ℕ) :=
  let x := Ring.probeUnit T (height W Δ) ^ 2
  legCost T k * (1 + x) * x

def tripleCost (T Δ : ℝ) (W : Peak.Windows) (k : ℕ) (η : ℝ) :=
  legCost T k * (8 * factor Δ η + Ring.probeUnit T (height W Δ) ^ 2) ^ 3

def pairCostAt (T : ℝ) (Γ : Ring.Gauge) (W : Peak.Windows) (k : ℕ) :=
  let x := Ring.probeUnit T (heightAt W Γ) ^ 2
  legCost T k * (1 + x) * x

def tripleCostAt (T : ℝ) (Γ : Ring.Gauge) (W : Peak.Windows) (k : ℕ) (η : ℝ) :=
  legCost T k * (8 * Γ.rate η + Ring.probeUnit T (heightAt W Γ) ^ 2) ^ 3

private theorem legCost_pos (hT : 0 ≤ T) (k : ℕ) : 0 < legCost T k := by
  have hg := Replica.Layer.growth_pos (show 0 ≤ Replica.Layer.cap T from
    mul_nonneg (sq_nonneg _) hT)
  dsimp only [legCost, Replica.Probe.fee]
  positivity

theorem pairCost_pos_at (hT : 0 ≤ T) (Γ : Ring.Gauge) (W : Peak.Windows) (k : ℕ) :
    0 < pairCostAt T Γ W k := by
  have hc := legCost_pos hT k
  have hu := Ring.probeUnit_pos hT
    (show 0 < heightAt W Γ from zero_lt_one.trans_le (le_max_left _ _))
  dsimp only [pairCostAt]
  positivity

theorem tripleCost_pos_at (hT : 0 ≤ T) (Γ : Ring.Gauge) (W : Peak.Windows) (k : ℕ) (hη : 0 < η) :
    0 < tripleCostAt T Γ W k η := by
  have hc := legCost_pos hT k
  have hf := Γ.pos hη
  unfold tripleCostAt
  positivity

private theorem cost_eq_at (he : Ends W R c n k P N) (hb : ∀ l ∈ N, b l.2 = r) (Γ : Ring.Gauge) (T : ℝ) :
    probeCost T P N * Ring.massAt Γ b P N = legCost T k * charged Γ r k := by
  have hn : N.map (fun l => Γ.rate (b l.2)) = N.map (fun _ => Γ.rate r) :=
    List.map_congr_left fun l hl => congrArg (Γ.rate) (hb l hl)
  rw [Ring.massAt, hn, List.map_const', List.prod_replicate, probeCost, he.lengths.1,
    he.lengths.2, ← mul_assoc]
  rfl

private theorem pair_factor {F U G x : ℝ} (hF : 0 ≤ F) (hU : 0 ≤ U) (hG : 0 ≤ G)
    (hx : 0 ≤ x) : F * U * (G + x) * x ≤ F * (1 + x) * x * U * (G + 1) := by
  have h : G + x ≤ (1 + x) * (G + 1) := by
    nlinarith only [mul_nonneg hx hG]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h
    (mul_nonneg hF hU)) hx).trans_eq ?_
  ring

section

variable {Q : BudgetAt ν z Γ} {S : Stack} {V : Finset ℝ}

theorem pair_bound_at (hp : S.ValidAt Γ Q.C Q.M Q.T Q.η) (ht : 0 ≤ S.dose)
    (hV : ∀ v ∈ V, 0 < v) (W : Peak.Windows) (k : ℕ) :
    ∀ᶠ n : ℕ in Γ.net, ∀ {b : Site → ℝ} {P N : Legs} {R c r : ℝ},
      Ends W R c n k P N → (∀ l ∈ N, b l.2 = r) → 0 < r → Range V b →
      ScreenAt n S.radius S.zone b P N (probeSites W n : Set Site) (heightAt W Γ) Γ →
      PairBound W n (link ν z n) (extra ν z S n P N) (pairCostAt Q.T Γ W k * charged Γ r k) := by
  filter_upwards [Ring.PlanAt.pair_le hp Q.control Q.capacity hV ht]
    with n hn b P N R c r he hf hr hb hs i hi j hj
  have hm := hn hb hs Finset.univ (i := i) (j := j) hi hj
  have hg : 0 ≤ link ν z n i j :=
    mul_nonneg (sq_nonneg _) (NonGaussian.Threshold.twoPoint_nonneg Q.control.free _)
  rw [extra_pair]
  rw [cost_eq_at he hf] at hm
  exact hm.trans (pair_factor (legCost_pos Q.total k).le (charged_pos Γ hr k).le
    hg (sq_nonneg _))

private theorem apart_dist {i j : Site} (hi : i ∈ probeSites W n) (hj : j ∈ probeSites W n)
    (ha : (i,j) ∉ near W n η) : η ≤ dist (point n i) (point n j) :=
  le_of_not_ge fun h => ha (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi,hj⟩,h⟩)

theorem triple_bound_at (hp : S.ValidAt Γ Q.C Q.M Q.T Q.η) (ht : 0 ≤ S.dose)
    (hV : ∀ v ∈ V, 0 < v) (W : Peak.Windows) (k : ℕ) (hη : 0 < η) :
    ∀ᶠ n : ℕ in Γ.net, ∀ {b : Site → ℝ} {P N : Legs} {R c r : ℝ},
      Ends W R c n k P N → (∀ l ∈ N, b l.2 = r) → Range V b →
      ScreenAt n S.radius S.zone b P N (probeSites W n : Set Site) (heightAt W Γ) Γ →
      TripleBound W n (extra ν z S n P N) η (tripleCostAt Q.T Γ W k η * charged Γ r k) := by
  have hu : 0 ≤ 8 * Γ.rate η := mul_nonneg (by norm_num) (Γ.pos hη).le
  filter_upwards [Ring.PlanAt.triple_le hp Q.control Q.capacity hV ht,
    Q.control.edge hη] with n hn hg b P N R c r he hf hb hs a ha
  obtain ⟨hm, hd⟩ := Finset.mem_filter.mp ha
  obtain ⟨hi,hjk⟩ := Finset.mem_product.mp hm
  obtain ⟨hj,hk⟩ := Finset.mem_product.mp hjk
  have hl := hn hb hs Finset.univ (i := a.1) (j := a.2.1) (k := a.2.2) hi hj hk hu
    (hg _ _ (apart_dist hi hj hd.1)) (hg _ _ (apart_dist hi hk hd.2.1))
    (hg _ _ (apart_dist hj hk hd.2.2))
  rw [extra_triple]
  rw [cost_eq_at he hf, mul_right_comm] at hl
  exact hl

end

theorem pairCost_pos (hT : 0 ≤ T) (Δ : ℝ) (W : Peak.Windows) (k : ℕ) :
    0 < pairCost T Δ W k :=
  pairCost_pos_at hT (Ring.homogeneous Δ) W k

theorem tripleCost_pos (hT : 0 ≤ T) (Δ : ℝ) (W : Peak.Windows) (k : ℕ) (hη : 0 < η) :
    0 < tripleCost T Δ W k η :=
  tripleCost_pos_at hT (Ring.homogeneous Δ) W k hη

variable {Q : Budget ν z Δ} {S : Stack} {V : Finset ℝ}

theorem pair_bound (hp : S.Valid Δ Q.C Q.M Q.T Q.η) (ht : 0 ≤ S.dose)
    (hV : ∀ v ∈ V, 0 < v) (W : Peak.Windows) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ {b : Site → ℝ} {P N : Legs} {R c r : ℝ},
      Ends W R c n k P N → (∀ l ∈ N, b l.2 = r) → 0 < r → Range V b →
      Screen n S.radius S.zone b P N (probeSites W n : Set Site) (height W Δ) Δ →
      PairBound W n (link ν z n) (extra ν z S n P N) (pairCost Q.T Δ W k * unit Δ r k) := by
  filter_upwards [pair_bound_at (Q := Q.general) (S := S) hp.general ht hV W k]
    with n hn b P N R c r he hf hr hb hs
  exact hn he hf hr hb hs.general

theorem triple_bound (hp : S.Valid Δ Q.C Q.M Q.T Q.η) (ht : 0 ≤ S.dose)
    (hV : ∀ v ∈ V, 0 < v) (W : Peak.Windows) (k : ℕ) (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ∀ {b : Site → ℝ} {P N : Legs} {R c r : ℝ},
      Ends W R c n k P N → (∀ l ∈ N, b l.2 = r) → Range V b →
      Screen n S.radius S.zone b P N (probeSites W n : Set Site) (height W Δ) Δ →
      TripleBound W n (extra ν z S n P N) η (tripleCost Q.T Δ W k η * unit Δ r k) := by
  filter_upwards [triple_bound_at (Q := Q.general) (S := S) hp.general ht hV W k hη]
    with n hn b P N R c r he hf hb hs
  exact hn he hf hb hs.general

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe.Estimate
end
