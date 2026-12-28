module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Test.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Flow.General
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe.Estimate
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe.Estimate.Core
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe.Scale

/-! Use the stage's common preparation to pay for the two-probe and
separated three-probe observations. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Test

open Collision Filter
open scoped Classical
open Collision.Ring (Stack Range ScreenAt link)
open Collision.Projection (probeSites)
open Collision.Probe (Ends PairBound TripleBound extra heightAt charged charged_pos extra_pair
  extra_triple near)
open Collision.Probe.Estimate (pairCostAt tripleCostAt cost_eq_at pair_factor apart_dist legCost_pos)
open Collision.Replica.Free (Legs)
open NonGaussian.Harmonic.Spatial (point)

variable {ν : Path} {z : UnitFn} {Γ : Ring.Gauge} {η : ℝ}

variable {Q : BudgetAt ν z Γ} {S : Stack} {V : Finset ℝ}

theorem pair_bound_at (hp : S.ValidAt Γ Q.C Q.M Q.T Q.η) (ht : 0 ≤ S.dose)
    (hV : ∀ v ∈ V, 0 < v) (W : Peak.Windows) (k : ℕ) :
    ∀ᶠ n : ℕ in Γ.net, ∀ {b : Site → ℝ} {P N : Legs} {R c r : ℝ},
      Ends W R c n k P N → (∀ l ∈ N, b l.2 = r) → 0 < r → Range V b →
      ScreenAt n S.radius S.zone b P N (probeSites W n : Set Site) (heightAt W Γ) Γ →
      PairBound W n (link (ν n) z n) (extra (ν n) z S n P N) (pairCostAt Q.T Γ W k * charged Γ r k) := by
  filter_upwards [pair_le hp Q.control Q.capacity hV ht]
    with n hn b P N R c r he hf hr hb hs i hi j hj
  have hm := hn hb hs Finset.univ (i := i) (j := j) hi hj
  have hg : 0 ≤ link (ν n) z n i j :=
    mul_nonneg (sq_nonneg _) ((Q.control.free n).twoPoint_nonneg _)
  rw [extra_pair]
  rw [cost_eq_at he hf] at hm
  exact hm.trans (pair_factor (legCost_pos Q.total k).le (charged_pos Γ hr k).le
    hg (sq_nonneg _))

theorem triple_bound_at (hp : S.ValidAt Γ Q.C Q.M Q.T Q.η) (ht : 0 ≤ S.dose)
    (hV : ∀ v ∈ V, 0 < v) (W : Peak.Windows) (k : ℕ) (hη : 0 < η) :
    ∀ᶠ n : ℕ in Γ.net, ∀ {b : Site → ℝ} {P N : Legs} {R c r : ℝ},
      Ends W R c n k P N → (∀ l ∈ N, b l.2 = r) → Range V b →
      ScreenAt n S.radius S.zone b P N (probeSites W n : Set Site) (heightAt W Γ) Γ →
      TripleBound W n (extra (ν n) z S n P N) η (tripleCostAt Q.T Γ W k η * charged Γ r k) := by
  have hu : 0 ≤ 8 * Γ.rate η := mul_nonneg (by norm_num) (Γ.pos hη).le
  filter_upwards [triple_le hp Q.control Q.capacity hV ht,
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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Test
