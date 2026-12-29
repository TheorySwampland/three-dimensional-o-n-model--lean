module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Remote.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Remote.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Translate.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Terminal.Adjoint

/-! The reciprocal estimates give a genuine uniform spatial tail for
exterior projections. The cubic onset pays both the posterior cutoff and
the exponential cost of a full finite letter table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local

open Critical Reference MeasureTheory Meet Meet.Reading Meet.Reading.Orbit Filter Finset
open Letter.Packet.Field
open Recovery.Layer.Band (Tree)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical ENNReal Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}

omit [Nonempty A] in
theorem reciprocal_norm {κ : ℝ} (hκ : 0 < κ)
    (hK : ∀ y a, κ ≤ (K.rule y).mass a) (B : Finset Site) (x : ↥B → A) :
    ‖LocalTest.reciprocal K q B x‖ ≤ κ⁻¹ ^ B.card := by
  have hmass (y : ↥(K.support B) → A) : κ ^ B.card ≤ (K.block B y).mass x := by
    change κ ^ B.card ≤ ∏ i : ↥B, (K.rule (y ∘ K.address i)).mass (x i)
    calc
      κ ^ B.card = ∏ _ : ↥B, κ := by simp
      _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => hκ.le) (fun _ _ => hK _ _)
  rw [LocalTest.reciprocal,Lp.norm_def]
  have h := eLpNorm_le_of_ae_bound (p := (2:ℝ≥0∞)) (Lp.memLp _).aestronglyMeasurable
    (show ∀ᵐ σ ∂q.toMeasure, ‖(Hilbert.tests q).expand (K.support B)
        (fun y => ((K.block B y).mass x)⁻¹) σ‖ ≤ κ⁻¹ ^ B.card from by
      filter_upwards [Terminal.evaluate_word q (K.support B)
        (fun y => ((K.block B y).mass x)⁻¹)] with σ hσ
      rw [hσ,Function.comp_apply,Real.norm_of_nonneg
        (inv_nonneg.mpr ((K.block B ((K.support B).restrict σ)).positive x).le),inv_pow]
      exact inv_anti₀ (pow_pos hκ _) (hmass _))
  rw [measure_univ,ENNReal.one_rpow,one_mul] at h
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
    (ENNReal.toReal_ofReal (pow_nonneg (inv_nonneg.mpr hκ.le) _))

private theorem reciprocal_increment (e : Estimates hk) {B : Finset Site}
    (x : ↥B → A) {n j N : ℕ} (hB : K.support B ⊆ cubes.box n)
    (hj : cutoff e.H n ≤ j) (hN : j ≤ N) :
    let g := step hk (LocalTest.reciprocal K q B x)
    let C := (∑' k, Orbit.weight 1 k * e.s^k) * e.C
    ‖(source hk).localize (cubes.box N) g - (source hk).localize (cubes.box j) g‖ ≤
      C * ‖LocalTest.reciprocal K q B x‖ * e.s^j := by
  intro g C
  let Q := source hk
  let f := LocalTest.reciprocal K q B x
  let Z := ∑' k, Orbit.weight 1 k * e.s^k
  let d := g - Q.localize (cubes.box j) g
  have hd : Q.localize (cubes.box N) d =
      Q.localize (cubes.box N) g - Q.localize (cubes.box j) g := by
    rw [show d = _ from rfl,map_sub,Q.localize_large (cubes.increase hN)]
  have hb (k : ℕ) (hk' : j < k) :
      ‖Q.slice cubes k g‖ ≤ e.C * ((k+1:ℝ)*(e.s^2)^k) * ‖f‖ := by
    let a := fun y : ↥(K.support B) → A => ((K.block B y).mass x)⁻¹
    have he := e.space 1 n (a ∘ project hB) k (hj.trans_lt hk')
    rw [pow_one,← Tests.expand_refine] at he
    exact he
  have hfinite : ∑ k ∈ range (N+1), Orbit.weight 1 k * e.s^k ≤ Z :=
    (Orbit.weight_sum 1 e.space_pos e.space_lt).sum_le_tsum _ fun k _ =>
      mul_nonneg (zero_le_one.trans (Orbit.weight_one 1 k)) (pow_nonneg e.space_pos.le k)
  rw [← hd,← Sample.sum_slice]
  refine (norm_sum_le _ _).trans ?_
  have hsum :
      ∑ k ∈ range (N+1), ‖Q.slice cubes k d‖ ≤
        (∑ k ∈ range (N+1), Orbit.weight 1 k * e.s^k) * (e.C*‖f‖*e.s^j) := by
    rw [sum_mul]
    refine sum_le_sum fun k _ => ?_
    rw [show d = _ from rfl,Sample.slice_residual]
    by_cases h : k ≤ j
    · rw [ite_eq_left h,norm_zero]
      exact mul_nonneg
        (mul_nonneg (zero_le_one.trans (Orbit.weight_one _ _)) (pow_nonneg e.space_pos.le _))
        (mul_nonneg (mul_nonneg e.nonneg (norm_nonneg _)) (pow_nonneg e.space_pos.le _))
    · rw [ite_eq_right h]
      refine (hb k (lt_of_not_ge h)).trans ?_
      rw [pow_right_comm e.s 2 k]
      have he := pow_le_pow_of_le_one e.space_pos.le e.space_lt.le (lt_of_not_ge h).le
      calc
        e.C*((k+1:ℝ)*(e.s^k)^2)*‖f‖ =
            (Orbit.weight 1 k * e.s^k)*(e.C*‖f‖*e.s^k) := by simp [Orbit.weight]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left he (mul_nonneg e.nonneg (norm_nonneg _)))
          (mul_nonneg (zero_le_one.trans (Orbit.weight_one _ _)) (pow_nonneg e.space_pos.le _))
  refine hsum.trans ((mul_le_mul_of_nonneg_right hfinite
    (mul_nonneg (mul_nonneg e.nonneg (norm_nonneg _)) (pow_nonneg e.space_pos.le _))).trans_eq ?_)
  change Z * (e.C*‖f‖*e.s^j) = Z*e.C*‖f‖*e.s^j
  ring

theorem exterior_word_slice (e : Estimates hk) {B : Finset Site}
    (x : ↥B → A) {n j : ℕ} (hB : B ⊆ cubes.box j) (hS : K.support B ⊆ cubes.box n)
    (hj : cutoff e.H n ≤ j) :
    let F := (Hilbert.tests q).word B x
    let Y : Hilbert q := condExpL2 ℝ ℝ (exterior_finset_le (A := A) B) F
    let C := (∑' k, Orbit.weight 1 k * e.s^k) * e.C
    ‖(source hk).slice cubes (j+1) Y‖^2 ≤ C*‖LocalTest.reciprocal K q B x‖*e.s^j := by
  intro F Y C
  let Q := source hk
  let Z := Q.localize (cubes.box j \ B) F
  have hconv := ((exterior_limit hk B F).sub_const Z).norm.pow 2
  have hlim : ‖Y-Z‖^2 ≤ C*‖LocalTest.reciprocal K q B x‖*e.s^j := by
    refine le_of_tendsto hconv ((eventually_ge_atTop j).mono fun N hN => ?_)
    change ‖Q.localize (cubes.box (N+1) \ B) F - Z‖^2 ≤ _
    exact (block_compare_square hk hB (cubes.increase (hN.trans (Nat.le_succ _))) x).trans
      (reciprocal_increment e x hS hj (hN.trans (Nat.le_succ _)))
  have hb : ‖Y - Q.localize (cubes.box j) Y‖ ≤ ‖Y - Z‖ := by
    rw [Sample.localize_apply]
    have hZ : Q.projection (cubes.box j) Z = Z := by
      rw [← Sample.localize_apply]
      exact Q.localize_large sdiff_subset F
    have h := Q.best (cubes.box j) (fun y => Q.average (cubes.box j) y Z) Y
    change (Hilbert.tests q).expand (cubes.box j) (fun y => Q.average (cubes.box j) y Z) = Z at hZ
    rw [hZ] at h
    exact h
  exact (pow_le_pow_left₀ (norm_nonneg _) ((Orbit.slice_bound hk j Y).trans hb) _).trans hlim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local
end
