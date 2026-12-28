module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Odd.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Volume.Pairing

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Filter MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace Insertion.Radial.Mirror

/-! An estimate on balanced two-endpoint readings excludes magnetic
inversion-odd states below the endpoint exponent. Neither a spectral
resolution nor a uniform constant over point words is needed. -/

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ s t p d : ℝ} {i j : Fin 3}
    {x y : Space G Δ}

open Fixed.Construction.Visible

variable {q : ℝ}

/-- The constant may depend on both words. -/
def Gain (K : Kernel 2) (Δ q : ℝ) : Prop :=
  ∀ x y : Word, Balanced y.label → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
    |Endpoint.pairing K Δ n x y - Endpoint.pairing K Δ n x (antipode y)| ≤
      C * ((1/256:ℝ)^n)^q

def difference (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ) (x : Word) :=
  vector G Δ x - vector G Δ (antipode x)

private def scale (n : ℕ) : ℝ := (1/256) * (1/256)^n

private theorem valid (n : ℕ) : UnitRadius (scale n) :=
  Volume.scale_valid Volume.step_valid Volume.step_valid n

theorem Gain.inner (h : Gain (spin G) Δ q) (hc : G.IsConformal (fun _ => Δ))
    (hb : BoundedOrbit G Δ) (a b : Word) (he : Balanced b.label) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      |⟪vector G Δ a, flow G Δ ((1/256) * (1/256)^n) (difference G Δ b)⟫_ℝ| ≤
      C * ((1/256:ℝ)^n)^q := by
  obtain ⟨C,hC,hb'⟩ := h a b he
  have hM := mul_pos (inv_pos.mpr (a.scale_pos Δ)) (energy_pos Δ a.length
    (by norm_num : (0:ℝ) < 256))
  refine ⟨_,mul_pos hM hC,fun n => ?_⟩
  rw [difference,map_sub,inner_sub_right,Volume.point_formula hc hb,
    Volume.point_formula hc hb,← mul_sub,abs_mul,abs_of_pos hM,mul_assoc _ C]
  exact mul_le_mul_of_nonneg_left (hb' n) hM.le

private theorem square_le (hc : G.IsConformal (fun _ => Δ)) (hb : BoundedOrbit G Δ)
    (hx : x ∈ Band G Δ p) (ht : UnitRadius t) (f : Space G Δ) :
    ⟪x,f⟫_ℝ ^ 2 ≤ ‖x‖ ^ 2 * t^(-p) * ⟪f,flow G Δ t f⟫_ℝ := by
  have hu := pow_le_pow_left₀ (abs_nonneg _) (band_estimate hc hb hx ht.sqrt f) 2
  rw [sq_abs, mul_pow, mul_pow, flow_norm_sq hc hb ht, sq ((Real.sqrt t)^(-p)),
    ← Real.mul_rpow (Real.sqrt_nonneg t) (Real.sqrt_nonneg t),
    Real.mul_self_sqrt ht.1.le] at hu
  exact hu

theorem Gain.orthogonal (h : Gain (spin G) Δ q) (hc : G.IsConformal (fun _ => Δ))
    (hb : BoundedOrbit G Δ) (hx : x ∈ Band G Δ p) (hp : p < q)
    (a : Word) (he : Balanced a.label) :
    ⟪x,difference G Δ a⟫_ℝ = 0 := by
  obtain ⟨C,_,hC⟩ := h.inner hc hb a a he
  obtain ⟨D,_,hD⟩ := h.inner hc hb (antipode a) a he
  let A := ‖x‖^2 * (1/256:ℝ)^(-p) * (C + D)
  have h₀ := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/256) (by norm_num : (1/256:ℝ) < 1)
  have ht := (h₀.rpow_const (p := q-p) (Or.inr (sub_nonneg.mpr hp.le))).const_mul A
  rw [Real.zero_rpow (sub_pos.mpr hp).ne',mul_zero] at ht
  apply sq_eq_zero_iff.mp
  refine le_antisymm (ge_of_tendsto ht (.of_forall fun n => ?_)) (sq_nonneg _)
  let u := difference G Δ a
  have hm : ⟪u,flow G Δ (scale n) u⟫_ℝ ≤ (C+D) * ((1/256:ℝ)^n)^q := by
    change ⟪vector G Δ a - vector G Δ (antipode a),_⟫_ℝ ≤ _
    rw [inner_sub_left,add_mul]
    exact le_trans (le_abs_self _) ((abs_sub ..).trans (add_le_add (hC n) (hD n)))
  refine (square_le hc hb hx (valid n) u).trans ?_
  have h₁ : 0 < (1/256:ℝ)^n := by positivity
  refine (mul_le_mul_of_nonneg_left hm
    (mul_nonneg (sq_nonneg _) (Real.rpow_pos_of_pos (valid n).1 _).le)).trans_eq ?_
  dsimp only [scale,A]
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 1/256) h₁.le, sub_eq_add_neg,
    Real.rpow_add h₁]
  ring

theorem Gain.zero (h : Gain (spin G) Δ q) (hc : G.IsConformal (fun _ => Δ))
    (hb : BoundedOrbit G Δ) (hx : x ∈ Band G Δ p) (hp : p < q)
    (hi : Internal x) (ho : SpatialOdd x) : x = 0 := by
  apply inner_vector_ext
  intro a
  rw [inner_zero_left]
  by_cases ha : Balanced a.label
  · have he := h.orthogonal hc hb hx hp a ha
    rw [difference,inner_sub_right,ho a] at he
    linarith only [he]
  · exact hi a ha

end Insertion.Radial.Mirror

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end
