module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Flow.Majorant

/-! # Passing the common majorant to every row -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain


open MeasureTheory Filter
open scoped Topology
namespace Flow

open Posterior

variable {Ω : Type} [MeasurableSpace Ω] {ν : ProbabilityMeasure Ω}


variable {L t : ℝ} {I : Type} [Fintype I] {D : Ω → ℝ}

structure Covered (X : Curve ν) (D : Ω → ℝ) (t : ℝ) : Prop where
  value : ∀ ω, |X.val t ω| ≤ D ω
  speed : ∀ ω, |X.vel t ω| ≤ D ω
  acceleration : ∀ ω, |X.acc t ω| ≤ D ω

private def entry (X : Curve ν) (t : ℝ) (i : Fin 3) : Ω → ℝ :=
  ![X.val t, X.vel t, X.acc t] i

theorem cover {X : I → Curve ν} (hl : 64 ≤ L) (hm : (Fintype.card I : ℝ) ≤ 20 * L)
    (hx : ∀ i, Moderate (X i) L t) : ∃ D, Majorant ν L D ∧ ∀ i, Covered (X i) D t := by
  have hp : (Fintype.card (I × Fin 3) : ℝ) ≤ 64 * L := by
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
    linarith

  let A : I × Fin 3 → Ω → ℝ := fun p => entry (X p.1) t p.2
  have ha (p) : Modest ν L (A p) := by
    obtain ⟨i, j⟩ := p
    fin_cases j
    · exact (hx i).value
    · exact (hx i).speed
    · exact (hx i).acceleration
  obtain ⟨D, hd, he⟩ := majorant hl hp ha
  exact ⟨D, hd, fun i => ⟨he (i,0), he (i,1), he (i,2)⟩⟩

theorem Majorant.floor_cube (h : Majorant ν L D) (ω : Ω) : 4 ≤ D ω ^ 3 := by
  have he : 4 ≤ D ω := by linarith only [h.floor ω, h.large, sq_nonneg (L - 1)]
  exact he.trans (le_self_pow₀ (by linarith) (by decide))

theorem Majorant.sum {A : I → Ω → ℝ} (h : Majorant ν L D)
    (hm : (Fintype.card I : ℝ) ≤ L) (ha : ∀ i ω, |A i ω| ≤ 8 * D ω ^ 2) :
    Small (fun ω => ∑ i, A i ω) (fun ω => D ω ^ 3) 1 := by
  intro ω
  rw [pow_one]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => ha i ω).trans ?_)

  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hp : 8 * (Fintype.card I : ℝ) ≤ D ω := by
    linarith only [h.floor ω, hm, h.large, sq_nonneg (L - 8)]
  linarith only [mul_le_mul_of_nonneg_right hp (sq_nonneg (D ω))]

theorem Majorant.covers {S : I → Curve ν} (h : Majorant ν L D)
    (hm : (Fintype.card I : ℝ) ≤ L) (ha : ∀ i ω, |(S i).val t ω| ≤ 8 * D ω ^ 2)
    (hb : ∀ i ω, |(S i).vel t ω| ≤ 8 * D ω ^ 2)
    (hc : ∀ i ω, |(S i).acc t ω| ≤ 8 * D ω ^ 2) :
    CurveBound (Curve.sum S) (fun ω => D ω ^ 3) 1 t :=
  ⟨⟨h.sum hm ha, h.sum hm hb⟩, h.sum hm hc⟩

private theorem two_factors {a b d : ℝ} (ha : |a| ≤ 2 * d) (hb : |b| ≤ d) :
    |a * b| ≤ 2 * d ^ 2 := by
  rw [abs_mul]
  exact (mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)).trans_eq (by ring)

variable {X Y : Curve ν}

private theorem four_factors {a b c d r : ℝ} (ha : |a| ≤ 2 * r) (hb : |b| ≤ r)
    (hc : |c| ≤ 2 * r) (hd : |d| ≤ r) : |a * b + c * d| ≤ 4 * r ^ 2 :=
  (abs_add_le _ _).trans ((add_le_add (two_factors ha hb) (two_factors hc hd)).trans_eq
    (by ring))

theorem Covered.product (hx : Covered X D t) (hy : Covered Y D t) {x : ℝ}
    (h : ∀ ω, |x| ≤ D ω) :
    let Z := ((Curve.fixed (Window.const ν x)).sub X).mul Y
    (∀ ω, |Z.val t ω| ≤ 8 * D ω ^ 2) ∧ (∀ ω, |Z.vel t ω| ≤ 8 * D ω ^ 2) ∧
    (∀ ω, |Z.acc t ω| ≤ 8 * D ω ^ 2) := by
  have h₁ (ω) : |x - X.val t ω| ≤ 2 * D ω :=
    (abs_sub _ _).trans ((add_le_add (h ω) (hx.value ω)).trans_eq (two_mul _).symm)
  have h₂ (ω) : |0 - X.vel t ω| ≤ 2 * D ω := by
    rw [zero_sub, abs_neg]
    linarith only [hx.speed ω, abs_nonneg (X.vel t ω)]

  have h₃ (ω) : |0 - X.acc t ω| ≤ 2 * D ω := by
    rw [zero_sub, abs_neg]
    linarith only [hx.acceleration ω, abs_nonneg (X.acc t ω)]
  refine ⟨fun ω => (two_factors (h₁ ω) (hy.value ω)).trans ?_,
    fun ω => (four_factors (h₂ ω) (hy.value ω) (h₁ ω) (hy.speed ω)).trans ?_, ?_⟩
  · linarith only [sq_nonneg (D ω)]
  · linarith only [sq_nonneg (D ω)]
  intro ω
  exact (abs_add_le _ _).trans ((add_le_add
    (four_factors (h₃ ω) (hy.value ω) (h₂ ω) (hy.speed ω))
    (four_factors (h₂ ω) (hy.speed ω) (h₁ ω) (hy.acceleration ω))).trans_eq (by ring))

variable {S V : I → Curve ν} {y : I → ℝ}

theorem drive_bound (h : Majorant ν L D) (hb : Ball ν (table S t) y L)
    (hs : ∀ i, Covered (S i) D t) (hv : ∀ i, Covered (V i) D t) :
    CurveBound (drive S V y) (fun ω => D ω ^ 3) 1 t := by
  have he (i) := (hs i).product (hv i) (x := y i) (fun ω => (hb.coordinate i).trans (h.floor ω))
  exact h.covers hb.channels (fun i => (he i).1) (fun i => (he i).2.1) (fun i => (he i).2.2)

theorem budget (h : Majorant ν L D) (hb : Ball ν (table S t) y L)
    (hs : ∀ i, Covered (S i) D t) :
    Budget S y (fun ω => D ω ^ 3) (allowance L) t := by
  have hr (i ω) : |y i - (S i).val t ω| ≤ 2 * D ω :=
    (abs_sub _ _).trans ((add_le_add ((hb.coordinate i).trans (h.floor ω))
      ((hs i).value ω)).trans_eq (two_mul _).symm)
  have ht (i ω) : |0 - (S i).vel t ω| ≤ 2 * D ω := by
    rw [zero_sub, abs_neg]
    linarith only [(hs i).speed ω, abs_nonneg ((S i).vel t ω)]
  refine ⟨h.floor_cube, allowance_large h.large, ⟨?_, ?_⟩, fun _ => hb.mean h⟩
  · exact h.sum hb.channels fun i ω =>
      (two_factors (hr i ω) ((hs i).speed ω)).trans (by linarith only [sq_nonneg (D ω)])
  exact h.sum hb.channels fun i ω =>
    (four_factors (ht i ω) ((hs i).speed ω) (hr i ω) ((hs i).acceleration ω)).trans
      (by linarith only [sq_nonneg (D ω)])

end Flow

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain
end
