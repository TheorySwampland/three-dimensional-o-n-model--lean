module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cloud.Free
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cloud.Series
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A compact real source vanishes on the fixed holes. Only
the free points contribute short-distance prices. Neither the
number nor the order of the magnetic points affects the hole size. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point Config)
open scoped Topology ENNReal

open Mixed (Symbol Table)
open Stress.Fixed (Observable)
open Critical

variable {m n : ℕ} {δ R M : ℝ} {z : Config 2 m} {f : Point 2 → ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {t : ℕ → ℝ} {u : Ultrafilter ℕ}
    {X : ℕ → Observable} (A : Table u ν t X) (v : Fin m → Symbol)

structure Holes (δ R M : ℝ) (z : Config 2 m) (f : Point 2 → ℝ) : Prop where
  size : δ ∈ Ioc (0 : ℝ) 1
  positive : 0 < M
  fixed : Pairwise fun i j => δ ≤ dist (z i) (z j)
  away : ∀ i y, f y ≠ 0 → δ ≤ dist (z i) y
  support : ∀ y, f y ≠ 0 → y ∈ Metric.closedBall 0 R
  measurable : Measurable f
  bound : ∀ y, |f y| ≤ M

def packet (z : Config 2 m) (f : Point 2 → ℝ) (x : Config 2 n) :=
  external A v z x * ∏ i, f (x i)

def expense (δ M : ℝ) (n : ℕ) :=
  basePrice A δ v * (unitPrice A δ * M)^n

theorem Holes.injective (h : Holes δ R M z f) : Function.Injective z := by
  intro i j hij
  by_contra hh
  have hb : δ ≤ dist (z i) (z j) := h.fixed hh
  rw [hij, dist_self] at hb
  exact h.size.1.not_ge hb

theorem packet_nonzero {x : Config 2 n} (hx : packet A v z f x ≠ 0) (i : Fin n) :
    f (x i) ≠ 0 := by
  intro he
  exact hx (mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ i) he))

variable (h : Holes δ R M z f)
include h

theorem expense_pos (n : ℕ) : 0 < expense A v δ M n :=
  mul_pos (basePrice_pos A h.size.1 v) (pow_pos (mul_pos (unitPrice_pos A h.size.1) h.positive) _)

theorem packet_supported (n : ℕ) : Function.support (packet (n := n) A v z f) ⊆ cube R n :=
  fun _ hx i _ => h.support _ (packet_nonzero A v hx i)

theorem packet_measurable (n : ℕ) :
    AEStronglyMeasurable (packet A v z f) (volumeBox R n) :=
  (external_measurable A v h.injective R n).mul
    (Finset.measurable_prod _ fun i _ => h.measurable.comp (measurable_pi_apply i)).aestronglyMeasurable

theorem packet_bound (n : ℕ) :
    Bound A.β R (expense A v δ M n) 0 0 (packet (n := n) A v z f) := by
  filter_upwards [ae_free R n] with x hx
  have hp (i) := Real.rpow_pos_of_pos (near_pos hx i) (-A.β)
  refine ⟨fun i => near x i ^ (-A.β), fun i => ⟨(hp i).le, near_charge ..⟩, ?_⟩
  by_cases hh : packet A v z f x = 0
  · rw [hh, abs_zero]
    exact mul_nonneg (expense_pos A v h n).le (Finset.prod_nonneg fun i _ => (hp i).le)
  have ha : Apart δ z x := ⟨h.size, h.fixed, hx,
    fun i j => h.away i _ (packet_nonzero A v hh j)⟩
  have hv : |∏ i, f (x i)| ≤ M^n := by
    rw [Finset.abs_prod]
    exact (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => h.bound (x i))).trans_eq
      (Fin.prod_const _ _)
  rw [packet, abs_mul]
  exact (mul_le_mul (external_bound A v ha) hv (abs_nonneg _) ((abs_nonneg _).trans
    (external_bound A v ha))).trans_eq (by rw [expense, mul_pow]; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud
end
