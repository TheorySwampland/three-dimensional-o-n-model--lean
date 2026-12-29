module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Remote.Rate

/-! After a cubic number of spatial layers, the geometric localization of
the true posterior dominates the entire finite box's reciprocal cost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local

open Critical Reference MeasureTheory Meet Meet.Reading Meet.Reading.Orbit Filter Finset
open Letter.Packet.Field
open Recovery.Layer.Band (Tree)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical ENNReal Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ} (v : Model Q Δ m A)

theorem remote_spatial :
    ∃ L : ℕ, 1 ≤ L ∧ ∃ C ≥ (0:ℝ), ∃ r : ℝ, 0 < r ∧ r < 1 ∧
      ∀ n D : ℕ, n ≤ D → ∀ f : (↥(box n) → A) → ℝ,
        let Y : Hilbert v.q := condExpL2 ℝ ℝ (exterior_le (A := A) D)
          ((Hilbert.tests v.q).expand (box n) f)
        ∀ j ≥ L*(D+1)^3, ‖(source v.fixed).slice cubes j Y‖ ≤ C*r^j*‖f‖ := by
  let e := v.estimates
  let s := Real.sqrt e.s
  let r := Real.sqrt s
  have hs : 0 < s := Real.sqrt_pos.mpr e.space_pos
  have hs' : s < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by simpa using e.space_lt)
  have hr : 0 < r := Real.sqrt_pos.mpr hs
  have hr' : r < 1 := (Real.sqrt_lt' zero_lt_one).mpr (by simpa using hs')
  have hrs : r^2 = s := by rw [sq]; exact Real.mul_self_sqrt hs.le
  have hse : s^2 = e.s := Real.sq_sqrt e.space_pos.le
  obtain ⟨κ,hκ,hK⟩ := v.K.positive
  let η := max 1 κ⁻¹
  let c := (Fintype.card A : ℝ)
  have hc : 1 ≤ c := by
    change (1:ℝ) ≤ (Fintype.card A:ℝ)
    exact_mod_cast (Fintype.card_pos (α := A) : 1 ≤ Fintype.card A)
  have hη : 1 ≤ η := le_max_left _ _
  let u := (c*η)^27
  have hu : 0 ≤ u := pow_nonneg (mul_nonneg (zero_le_one.trans hc) (zero_le_one.trans hη)) _
  have ht : Tendsto (fun j : ℕ => u*r^j) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hr').const_mul u
  obtain ⟨d,hd⟩ := (ht.eventually_le_const zero_lt_one).exists
  let L₀ := max 1 (max d (e.H*(width m + m + 2)^3))
  let L := L₀+1
  let Z := (∑' k, Orbit.weight 1 k * e.s^k) * e.C
  have hZ : 0 ≤ Z := mul_nonneg
    (tsum_nonneg fun k => mul_nonneg (zero_le_one.trans (Orbit.weight_one ..))
      (pow_nonneg e.space_pos.le _)) e.nonneg
  refine ⟨L,by dsimp [L]; omega,Real.sqrt Z/r,by positivity,r,hr,hr',?_⟩
  intro n D hn f Y j hj
  have hL₀ : 1 ≤ L₀ := le_max_left _ _
  have hjp : 0 < j := by
    exact (Nat.mul_pos (by dsimp [L]; omega) (by positivity : 0 < (D+1)^3)).trans_le hj
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hjp.ne'
  let V := (D+1)^3
  let B := box D
  have hV : 1 ≤ V := Nat.pow_pos (Nat.succ_pos D)
  have hJ : L₀*V ≤ j := by
    change (L₀+1)*V ≤ j+1 at hj
    rw [Nat.add_mul,one_mul] at hj
    omega
  have hdj : d*V ≤ j := (Nat.mul_le_mul_right V ((le_max_left d _).trans
    (le_max_right (1:ℕ) _))).trans hJ
  have hD : D+1 ≤ j := (Nat.le_self_pow (by decide : 3 ≠ 0) (D+1)).trans
    ((Nat.le_mul_of_pos_left _ hL₀).trans hJ)
  have hB : B ⊆ cubes.box j := cubes.increase hD
  let N := Tree.combine D m + 1
  have hS : v.K.support B ⊆ cubes.box N := Terminal.support v.interior D
  have hN : N+1 ≤ (width m+m+2)*(D+1) := by
    dsimp [N,Tree.combine]
    nlinarith
  have hcut : cutoff e.H N ≤ j := by
    refine (Nat.mul_le_mul_left e.H (Nat.pow_le_pow_left hN 3)).trans ?_
    rw [Nat.mul_pow,← Nat.mul_assoc]
    exact (Nat.mul_le_mul_right V ((le_max_right d _).trans
      (le_max_right (1:ℕ) _))).trans hJ
  have hcard : B.card ≤ 27*V := by
    rw [show B = box D from rfl,StatisticalMechanics.PhaseDiagram.Pressure.box_card,
      show 27*V = (3*(D+1))^3 by dsimp only [V]; ring]
    exact Nat.pow_le_pow_left (by omega) _
  let Lp : Hilbert v.q →L[ℝ] Hilbert v.q :=
    ((source v.fixed).slice cubes (j+1)).comp
      ((lpMeas ℝ ℝ (Reference.exterior A B) 2 v.q.toMeasure).subtypeL.comp
        (condExpL2 ℝ ℝ (exterior_finset_le B)))
  have hword (x : ↥B → A) :
      ‖Lp ((Hilbert.tests v.q).word B x)‖ ≤ Real.sqrt Z * η^B.card * s^j := by
    have hb := exterior_word_slice e x hB hS hcut
    have hrec : ‖LocalTest.reciprocal v.K v.q B x‖ ≤ η^B.card :=
      (reciprocal_norm (q := v.q) hκ hK B x).trans
      (pow_le_pow_left₀ (inv_nonneg.mpr hκ.le) (le_max_right _ _) _)
    apply le_of_sq_le_sq (hb.trans ?_) (by positivity)
    rw [mul_pow,mul_pow,Real.sq_sqrt hZ,pow_right_comm s j 2,hse]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hZ)
      (pow_nonneg e.space_pos.le _)
    exact hrec.trans (le_self_pow₀ (one_le_pow₀ hη) (by decide : 2 ≠ 0))
  let emb : box n ⊆ B := fun x hx =>
    mem_box_norm.mpr ((mem_box_norm.mp hx).trans (by exact_mod_cast hn))
  have hF : ‖(source v.fixed).slice cubes (j+1) Y‖ ≤ Real.sqrt Z * u^V * s^j * ‖f‖ := by
    change ‖Lp ((Hilbert.tests v.q).expand (box n) f)‖ ≤ _
    rw [(Hilbert.tests v.q).expand_refine emb,Tests.expand,map_sum]
    refine (norm_sum_le _ _).trans ?_
    have hsum :
        (∑ x : ↥B → A, ‖Lp (f (project emb x) • (Hilbert.tests v.q).word B x)‖) ≤
          ∑ _ : ↥B → A, ‖f‖ * (Real.sqrt Z * η^B.card * s^j) := by
      refine sum_le_sum fun x _ => ?_
      rw [map_smul,norm_smul]
      exact mul_le_mul (norm_le_pi_norm f _) (hword x) (norm_nonneg _) (norm_nonneg _)
    refine hsum.trans ?_
    simp only [sum_const,card_univ,Fintype.card_fun,Fintype.card_coe,nsmul_eq_mul,Nat.cast_pow]
    change c^B.card * (‖f‖ * (Real.sqrt Z*η^B.card*s^j)) ≤ _
    calc
      _ = Real.sqrt Z * (c*η)^B.card * s^j * ‖f‖ := by rw [mul_pow]; ring
      _ ≤ _ := by
        have hpow : (c*η)^B.card ≤ u^V := by
          rw [show u^V = (c*η)^(27*V) by simp only [u,pow_mul]]
          exact pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hc hη) hcard
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (Real.sqrt_nonneg _))
            (pow_nonneg hs.le _)) (norm_nonneg _)
  have hpay : u^V*r^j ≤ 1 := by
    calc
      _ ≤ u^V*r^(d*V) := mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one hr.le hr'.le hdj) (pow_nonneg hu _)
      _ = (u*r^d)^V := by rw [mul_pow,pow_mul]
      _ ≤ 1 := pow_le_one₀ (mul_nonneg hu (pow_nonneg hr.le _)) hd
  refine hF.trans ?_
  rw [← hrs,pow_right_comm r 2 j,sq,pow_succ]
  calc
    Real.sqrt Z*u^V*(r^j*r^j)*‖f‖ = Real.sqrt Z*(u^V*r^j)*r^j*‖f‖ := by ring
    _ ≤ Real.sqrt Z*1*r^j*‖f‖ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpay (Real.sqrt_nonneg _))
        (pow_nonneg hr.le _)) (norm_nonneg _)
    _ = _ := by field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local
end
