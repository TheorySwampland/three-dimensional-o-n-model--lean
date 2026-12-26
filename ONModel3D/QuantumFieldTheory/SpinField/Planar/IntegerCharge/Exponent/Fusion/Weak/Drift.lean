module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Weak.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Quad.Law
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Quad.Triangle
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Basic.Separation
import Mathlib.Tactic.Linarith

/-! Moving the two points on the right of a four-point function.
Normalize by the two propagators from the same left anchor. The
triangle inequality then bounds the change by the two short pairs,
even when the points of one sign coincide. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Weak

open Scaling Scaling.Collision Filter QFTInfra.Foundation
open Estimate (Pair)
open Quad (Cross D)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ α : ℝ}
    {ι : Type*} {l : Filter ι} {X Y Y' : ι → Pair} {P Q : Pair} {v : ℝ}

theorem cross_eventually (hx : Tendsto X l (𝓝 P)) (hy : Tendsto Y l (𝓝 Q))
    (hc : Cross P.1 P.2 Q.1 Q.2) :
    ∀ᶠ i in l, Cross (X i).1 (X i).2 (Y i).1 (Y i).2 :=
  (Basic.distinct hx.fst_nhds hy.fst_nhds hc.1).and
    ((Basic.distinct hx.fst_nhds hy.snd_nhds hc.2.1).and
      ((Basic.distinct hx.snd_nhds hy.fst_nhds hc.2.2.1).and
        (Basic.distinct hx.snd_nhds hy.snd_nhds hc.2.2.2)))

private theorem reverse (ν : State) (z : UnitFn) (Δ : ℝ) (x y a b : Point 2) :
    D ν z Δ x y a b = D ν z Δ x y b a := by
  rw [D,D,Quad.comm_right,mul_comm]

private theorem difference (h : Quad.Data ν S z μ Δ α) {x y a b c e : Point 2}
    (ha : Cross x y a b) (hc : Cross x y c e) :
    |D ν z Δ x y a b - D ν z Δ x y c e| ≤ D ν z Δ x y a c + D ν z Δ x y b e := by
  have hcb : Cross x y c b := ⟨hc.1,ha.2.1,hc.2.2.1,ha.2.2.2⟩
  have h₁ := Quad.dist_triangle h ha hc.1 hc.2.2.1
  have h₂ := Quad.dist_triangle h hcb hc.2.1 hc.2.2.2
  have h₃ := Quad.dist_triangle h hc ha.2.1 ha.2.2.2
  have h₄ := Quad.dist_triangle h hcb ha.1 ha.2.2.1
  rw [reverse ν z Δ x y e b] at h₂
  rw [reverse ν z Δ x y c a] at h₄
  exact abs_le.mpr ⟨by linarith only [h₃,h₄], by linarith only [h₁,h₂]⟩

private noncomputable def denom (Δ : ℝ) (P Q : Pair) : ℝ :=
  powerKernel Δ P.1 Q.1 * powerKernel Δ P.1 Q.2

private theorem denom_ne (Δ : ℝ) (hc : Cross P.1 P.2 Q.1 Q.2) : denom Δ P Q ≠ 0 :=
  (mul_pos (powerKernel_pos Δ hc.1) (powerKernel_pos Δ hc.2.1)).ne'

private theorem denom_limit (Δ : ℝ) (hx : Tendsto X l (𝓝 P)) (hy : Tendsto Y l (𝓝 Q))
    (hc : Cross P.1 P.2 Q.1 Q.2) :
    Tendsto (fun i => denom Δ (X i) (Y i)) l (𝓝 (denom Δ P Q)) := by
  have row {y : ι → Point 2} {a : Point 2} (ht : Tendsto y l (𝓝 a)) (ha : P.1 ≠ a) :
      Tendsto (fun i => powerKernel Δ (X i).1 (y i)) l (𝓝 (powerKernel Δ P.1 a)) :=
    ((Quad.d_cont.tendsto _).comp (hx.fst_nhds.prodMk_nhds ht)).rpow_const
      (.inl (Quad.d_pos ha).ne')
  exact (row hy.fst_nhds hc.1).mul (row hy.snd_nhds hc.2.1)

private noncomputable def weighted (ν : State) (z : UnitFn) (Δ w : ℝ) (P Q : Pair) : ℝ :=
  w * D ν z Δ P.1 P.2 Q.1 Q.2

private theorem weighted_limit (Δ : ℝ) {w : ι → ℝ}
    (hx : Tendsto X l (𝓝 P)) (hy : Tendsto Y l (𝓝 Q)) (hc : Cross P.1 P.2 Q.1 Q.2)
    (hm : Tendsto (fun i => w i * Ordered.value ν z (X i) (Y i)) l (𝓝 v)) :
    Tendsto (fun i => weighted ν z Δ (w i) (X i) (Y i)) l (𝓝 (v / denom Δ P Q)) := by
  refine (hm.div (denom_limit Δ hx hy hc) (denom_ne Δ hc)).congr fun i => ?_
  rw [weighted,D,← mul_div_assoc]
  rfl

theorem change (h : Quad.Data ν S z μ Δ α) {w : ι → ℝ} (hw : ∀ᶠ i in l, 0 ≤ w i)
    (hx : Tendsto X l (𝓝 P)) (hy : Tendsto Y l (𝓝 Q)) (hy' : Tendsto Y' l (𝓝 Q))
    (hc : Cross P.1 P.2 Q.1 Q.2)
    (hm : Tendsto (fun i => w i * Ordered.value ν z (X i) (Y i)) l (𝓝 v))
    (h₁ : Tendsto (fun i => w i * Ordered.value ν z (X i) ((Y i).1,(Y' i).1)) l (𝓝 0))
    (h₂ : Tendsto (fun i => w i * Ordered.value ν z (X i) ((Y i).2,(Y' i).2)) l (𝓝 0)) :
    Tendsto (fun i => w i * Ordered.value ν z (X i) (Y' i)) l (𝓝 v) := by
  have e₁ := weighted_limit Δ hx (hy.fst_nhds.prodMk_nhds hy'.fst_nhds)
    ⟨hc.1,hc.1,hc.2.2.1,hc.2.2.1⟩ h₁
  have e₂ := weighted_limit Δ hx (hy.snd_nhds.prodMk_nhds hy'.snd_nhds)
    ⟨hc.2.1,hc.2.1,hc.2.2.2,hc.2.2.2⟩ h₂
  have err := e₁.add e₂
  rw [zero_div,zero_div,zero_add] at err
  have hnew : Tendsto (fun i => weighted ν z Δ (w i) (X i) (Y' i)) l
      (𝓝 (v / denom Δ P Q)) := by
    apply (weighted_limit Δ hx hy hc hm).congr_dist
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ err
    filter_upwards [hw,cross_eventually hx hy hc,cross_eventually hx hy' hc] with i hi hL hR
    simp only [Real.dist_eq,weighted,← mul_sub,abs_mul,abs_of_nonneg hi,← mul_add]
    exact mul_le_mul_of_nonneg_left (difference h hL hR) hi
  have hprod := hnew.mul (denom_limit Δ hx hy' hc)
  rw [div_mul_cancel₀ _ (denom_ne Δ hc)] at hprod
  refine hprod.congr' ?_
  filter_upwards [cross_eventually hx hy' hc] with i hi
  change w i * (Ordered.value ν z (X i) (Y' i) / denom Δ (X i) (Y' i)) *
    denom Δ (X i) (Y' i) = _
  rw [mul_assoc,div_mul_cancel₀ _ (denom_ne Δ hi)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Weak
