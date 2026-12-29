module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Digit.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Local.Green

/-! At every finite stationary order, compatible left readings factor
through the actual projection at that energy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Projection

open Critical Reference Module MvPowerSeries Finset IsLocalRing
open Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Outer Inner Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Period.Mark.Slice (Order move move_apply order_move order_zero order_top)
open LocalTest (regular)
open scoped Classical

section Linear

variable {α ι κ B : Type} [Fintype α] [DecidableEq α] [Fintype ι] [Fintype κ] [DecidableEq κ]
    [CommRing B] [Algebra ℝ B] {E : Type*} [AddCommGroup E] [Module ℝ E]
    (φ : MvPowerSeries α ℝ →ₐ[ℝ] B)

private def initialRead (L : Dual ℝ B)
    (D : Series α E →ₗ[MvPowerSeries α ℝ] MvPowerSeries α ℝ) : Dual ℝ E where
  toFun y := L (φ (D (embed y)))
  map_add' x y := by
    have h : (embed (x+y) : Series α E) = embed x + embed y := by
      apply Series.ext
      intro j
      rw [term_embed,map_add,term_embed,term_embed]
      split <;> simp
    rw [h,map_add,map_add,map_add]
  map_smul' c y := by
    have h : (embed (c • y) : Series α E) = (C c : MvPowerSeries α ℝ) • embed y := by
      apply Series.ext
      intro j
      rw [term_embed,term_C,term_embed]
      split <;> simp
    rw [h,map_smul,smul_eq_mul,map_mul,c_eq_algebraMap,AlgHom.commutes,
      ← Algebra.smul_def,map_smul,RingHom.id_apply]

private theorem vanish {M : ℕ}
    (ht : maximalIdeal (MvPowerSeries α ℝ)^(M+1) ≤ RingHom.ker φ.toRingHom)
    {P G : Module.End ℝ E} {U : κ → E} {J : κ → Dual ℝ E}
    (hg : Letter.Center.Splits P U J G)
    {T : Module.End (MvPowerSeries α ℝ) (Series α E)}
    (hT : ∀ x, term 0 (T x) = P (term 0 x))
    (V : κ → Series α E) (hV : ∀ j, term 0 (V j) = U j)
    (D : ι → Series α E →ₗ[MvPowerSeries α ℝ] MvPowerSeries α ℝ)
    (H : Matrix ι ι (MvPowerSeries α ℝ))
    (hH : ∀ i j, constantCoeff (H i j) = 0)
    (hD : ∀ i x, φ (D i (T x)) = φ (D i x) + ∑ j, φ (H i j) * φ (D j x))
    (hz : ∀ i j, D i (V j) = 0) :
    ∀ i x, φ (D i x) = 0 := by
  have hdual (n : ℕ) (L : Dual ℝ B) (hL : Order φ n L) :
      ∀ i x, L (φ (D i x)) = 0 := by
    induction n generalizing L with
    | zero => exact fun i x => order_zero φ hL (D i x)
    | succ n ih =>
      have hm (f : MvPowerSeries α ℝ) (hf : constantCoeff f = 0) (i : ι) (x : Series α E) :
          L (φ f * φ (D i x)) = 0 :=
        ih (move L (φ f)) (order_move φ hL hf) i x
      have hinit (i : ι) (x : Series α E) :
          L (φ (D i x)) = L (φ (D i (embed (term 0 x)))) := by
        apply sub_eq_zero.mp
        rw [← map_sub,← map_sub,← map_sub]
        obtain ⟨u,hu⟩ := remainder x
        rw [hu,map_sum,map_sum,map_sum]
        refine sum_eq_zero fun j _ => ?_
        rw [map_smul,smul_eq_mul,map_mul]
        exact hm _ (constantCoeff_X j) i (u j)
      intro i x
      let R := initialRead φ L (D i)
      have hfixed (y : E) : R (P y) = R y := by
        change L (φ (D i (embed (P y)))) = L (φ (D i (embed y)))
        have h := hinit i (T (embed y))
        rw [hT,initial] at h
        rw [← h,hD,map_add,map_sum]
        simp only [hm _ (hH i _) _ _,sum_const_zero,add_zero]
      have hmode (j : κ) : R (U j) = 0 := by
        change L (φ (D i (embed (U j)))) = 0
        rw [← hV,← hinit,hz,map_zero,map_zero]
      have hy (y : E) : R y = 0 := by
        have h := congrArg R (hg.inverse y)
        simp only [map_sub,hfixed,sub_self,map_sum,map_smul,hmode,smul_zero,sum_const_zero,
          sub_zero] at h
        exact h.symm
      rw [hinit]
      exact hy (term 0 x)
  intro i x
  apply (Module.forall_dual_apply_eq_zero_iff ℝ _).mp
  exact fun L => hdual (M+1) L (order_top φ ht L) i x

end Linear

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ d : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r} {he : Outer v} {z : Level s he d}
    (p : Projection z)
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F) (M : ℕ)

set_option maxHeartbeats 800000 in
theorem factor (hd : d ≤ 3) (hi : Inner v)
    {ι : Type} [Fintype ι]
    (D : ι → Series (Fin r) (regular v.fixed) →ₗ[MvPowerSeries (Fin r) ℝ] MvPowerSeries (Fin r) ℝ)
    (H : Matrix ι ι (MvPowerSeries (Fin r) ℝ))
    (hH : ∀ i j, constantCoeff (H i j) = 0)
    (hD : ∀ i x, a.eval M (D i (rescale s d x)) =
      a.eval M (D i x) + ∑ j, a.eval M (H i j) * a.eval M (D j x))
    (i : ι) (x : Series (Fin r) (regular v.fixed)) :
    a.eval M (D i x) = ∑ j, a.eval M (D i (z.column j)) * a.eval M (p.row j x) := by
  obtain ⟨U,G,hG⟩ := energy_split hd he hi (high_absolute v he)
  have hU (j : EnergyIndex v d) : term 0 (z.column j) = U j := by
    apply sub_eq_zero.mp
    refine atEnergy_fixed_eq_zero hd he _ ?_ ?_
    · funext k
      change Letter.Packet.row (energyReadings (d := d) he) k (term 0 (z.column j) - U j) = 0
      rw [map_sub,hG.pin,← evaluate_coeff,z.normal]
      split <;> simp
    · rw [map_sub,z.base,hG.fixed]
  let R (j : ι) := D j - (D j).comp p.operator
  have hr (j : ι) (y : Series (Fin r) (regular v.fixed)) :
      a.eval M (R j (rescale s d y)) =
        a.eval M (R j y) + ∑ k, a.eval M (H j k) * a.eval M (R k y) := by
    simp only [R,LinearMap.sub_apply,LinearMap.comp_apply,map_sub]
    rw [p.commute,hD j y,hD j (p.operator y),add_sub_add_comm]
    simp only [mul_sub,sum_sub_distrib]
  have hz (j : ι) (k : EnergyIndex v d) : R j (z.column k) = 0 := by
    simp only [R,LinearMap.sub_apply,LinearMap.comp_apply,p.column,sub_self]
  have h : a.eval M (R i x) = 0 :=
    vanish (α := Fin r) (ι := ι) (κ := EnergyIndex v d) (E := regular v.fixed)
      (P := atEnergy d v) (G := G) (U := U)
      (J := Letter.Packet.row (energyReadings (d := d) he))
      (T := rescale s d) (a.eval M) (M := M) (a.eval_tail M) hG (start s d)
        z.column hU R H hH hr hz i x
  have hx : a.eval M (D i x) = a.eval M (D i (p.operator x)) :=
    sub_eq_zero.mp (by simpa only [R,LinearMap.sub_apply,LinearMap.comp_apply,map_sub] using h)
  rw [hx,p.apply,map_sum,map_sum]
  exact sum_congr rfl fun j _ => by rw [map_smul,smul_eq_mul,map_mul,mul_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local.Projection
end
