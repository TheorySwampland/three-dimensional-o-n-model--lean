module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Contact.Return.Combined
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Depletion.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Basic

/-! A first contact with the intact region pays one exterior
second moment. Its inner continuation has only the original finite
field and a magnetic reading at the wall in the depleted graph. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Contact.Return

open NonGaussian.Bridge Thermal.Length.Arrival
open Thermal.Length.Weak (ghost response_ghost fixed_nonneg)
open Thermal.Ring.Patch (magnet fixed)
open NonGaussian.Bridge.Chain.Signed (environment environment_residual)
open StatisticalMechanics.PhaseDiagram

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (g : NonGaussian.Bridge.Graph V E) (S H U W : Finset V) (x j : V) {t : ℝ}

private theorem residual (ht : 0 ≤ t) {q : Option V → ℝ} (hq : 0 ≤ q)
    (ho : q none = 1) (hr : q (some x) = 1) (hj : q (some j) = 1)
    (hi : ∀ i ∈ S, q (some i) = 1) :
    four (ghost g S ht) (some j) none (some x) (some x) q =
      four (ghost (environment g (q ∘ some)) S ht) (some j) none (some x) (some x) 1 := by
  have ht' : Thermal.Length.Source.table (q ∘ some) 1 = q := by
    funext i
    cases i with
    | none => exact ho.symm
    | some _ => rfl
  have he := Depletion.ghost_env g (q := q ∘ some) (S := S) hi ht
  rw [ht'] at he
  unfold four
  rw [← he]
  conv_lhs => rw [← mul_one q, environment_residual _ hq]
  simp only [Sector.ratePower_add,XY.Current.ratePower_single,Function.comp_apply,
    hr,hj,ho,Real.sqrt_one,one_mul]

theorem sharp (ht : 0 ≤ t) (hS : S ⊆ H) (hx : x ∉ U) (hj : j ∈ H)
    (hw : W ⊆ U) (h : H ⊆ U \ W)
    (hcut : ∀ e, (g.left e ∈ U ∧ g.right e ∈ U) ∨ (g.left e ∉ U \ W ∧ g.right e ∉ U \ W))
    {q : Option V → ℝ} (hq : 0 ≤ q) (hu : q ≤ 1) (ho : q none = 1) (hr : q (some x) = 1)
    (hi : ∀ i ∈ H, q (some i) = 1) :
    four (ghost g S ht) (some j) none (some x) (some x) q ≤ Pair.moment g U x *
      (magnet (environment g (q ∘ some)) j S t + fixed (environment g (q ∘ some)) j W) := by
  let G := environment g (q ∘ some)
  rw [residual g S x j ht hq ho hr (hi j hj) (fun i h₀ => hi i (hS h₀))]
  have hs : S ⊆ U := hS.trans (h.trans Finset.sdiff_subset)
  have hm : 0 ≤ magnet G j S t :=
    (response_nonneg ..).trans_eq (response_ghost G S ht j)
  exact (single G S W x j ht hs hx (h hj) hw hcut).trans
    (mul_le_mul_of_nonneg_right (moment_mono g U (q := q ∘ some) (fun i => hu (some i)) x)
      (add_nonneg hm (fixed_nonneg ..)))

theorem bound (ht : 0 ≤ t) (hS : S ⊆ H) (hx : x ∉ U) (hj : j ∈ H)
    (hw : W ⊆ U) (h : H ⊆ U \ W)
    (hcut : ∀ e, (g.left e ∈ U ∧ g.right e ∈ U) ∨ (g.left e ∉ U \ W ∧ g.right e ∉ U \ W))
    {q : Option V → ℝ} (hq : 0 ≤ q) (hu : q ≤ 1) (ho : q none = 1) (hr : q (some x) = 1)
    (hi : ∀ i ∈ H, q (some i) = 1) :
    four (ghost g S ht) (some j) none (some x) (some x) q ≤ Pair.moment g U x *
      (2 * magnet (environment g (q ∘ some)) j S t + fixed (environment g (q ∘ some)) j W) := by
  have hm : 0 ≤ magnet (environment g (q ∘ some)) j S t :=
    (response_nonneg ..).trans_eq (response_ghost _ S ht j)
  refine (sharp g S H U W x j ht hS hx hj hw h hcut hq hu ho hr hi).trans
    (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (four_nonneg ..))
  exact le_mul_of_one_le_left hm (by norm_num)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Contact.Return
