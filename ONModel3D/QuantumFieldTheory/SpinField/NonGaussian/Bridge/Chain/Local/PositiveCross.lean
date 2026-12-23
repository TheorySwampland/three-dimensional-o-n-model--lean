module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.PositiveWick
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Total
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Plain
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Lawful

/-! A lower bound for the crossed mark. The exchange at two doubles of opposite sign leaves the product of the two outer legs up to a product of two arms. If one of these arms vanishes, the connected word of the crossed mark is strictly positive. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local

open MeasureTheory Filter Set QFTInfra.Foundation Threshold
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice
open Harmonic (Label kernel)
open Harmonic.Limit (value)
open Harmonic.Pair (profile)
open Harmonic.Spatial (point index)
open Qualification (amplitude amplitude_pos)
open StatisticalMechanics.PhaseDiagram.XY (evaluation)
open Dipole (corr corr_dipole corr_inv)
open scoped Topology
variable {ι : Type} {U : Ultrafilter ι} {v : ι → ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {η t : ℝ}
  {b : Point 2 → ℝ} {p q x y : Point 2}

/-- The pair of doubles against the four legs. -/
theorem mixed_lower (hν : IsFreeBoundaryState betaChi ν) (y x a b : Site) :
    Charge.kernel ν (y-x)*crossed ν y a x b ≤
      mixed ν y x a b*twoPoint ν (y-x)+vertex ν x b y*vertex ν y a x := by
  have h := Harmonic.Row.upper hν (evaluation y*evaluation a/(evaluation x*evaluation b)) y x b a
  simp only [Harmonic.Row.leg] at h
  have e₁ : evaluation y*evaluation a/(evaluation x*evaluation b)*evaluation y/evaluation x*evaluation b/evaluation a =
      (evaluation x*evaluation x/evaluation y^2)⁻¹ := by
    apply word_eq
    simp only [ofMul_mul,ofMul_div,ofMul_pow,ofMul_inv]
    abel
  have e₂ : evaluation y*evaluation a/(evaluation x*evaluation b)*evaluation y/evaluation x =
      evaluation y^2*evaluation a/(evaluation x^2*evaluation b) := by
    apply word_eq
    simp only [ofMul_mul,ofMul_div,ofMul_pow]
    abel
  have e₃ : evaluation y*evaluation a/(evaluation x*evaluation b)*evaluation b/evaluation a = evaluation y/evaluation x := by
    apply word_eq
    simp only [ofMul_mul,ofMul_div]
    abel
  have e₄ : evaluation y*evaluation a/(evaluation x*evaluation b)*evaluation y/evaluation a =
      (evaluation x*evaluation b/evaluation y^2)⁻¹ := by
    apply word_eq
    simp only [ofMul_mul,ofMul_div,ofMul_pow,ofMul_inv]
    abel
  have e₅ : evaluation y*evaluation a/(evaluation x*evaluation b)*evaluation b/evaluation x =
      evaluation y*evaluation a/evaluation x^2 := by
    apply word_eq
    simp only [ofMul_mul,ofMul_div,ofMul_pow]
    abel
  rw [e₁,e₂,e₃,e₄,e₅,corr_inv,corr_inv,corr_dipole hν] at h
  have e₆ : corr ν (evaluation x*evaluation x/evaluation y^2) = Charge.kernel ν (y-x) := vertex_double hν y x
  rw [e₆] at h
  exact h

variable (W : World ν η U v)
include W

theorem crossed_point (h : Function.Injective (Sum.elim ![p,q] ![x,y])) :
    Tendsto (fun i => mixed ν (index (v i) y) (index (v i) x) (index (v i) p) (index (v i) q)/
      (amplitude ν (2^(v i))^2*axial ν (2^(v i)))) U (𝓝 (value ν (U:Filter ι) v crossLabels (Sum.elim ![p,q] ![x,y]))) := by
  refine (W.joint.point crossLabels h).congr fun i => ?_
  refine Eq.trans ?_ (crossLabels_kernel W.joint.free _ ![index (v i) p,index (v i) q] ![index (v i) x,index (v i) y])
  change kernel _ _ _ _ = kernel _ _ _ _
  congr 1
  funext j; rcases j with j | j <;> fin_cases j <;> rfl

theorem double_limit (h : y ≠ x) : Tendsto (fun i => Charge.kernel ν (index (v i) y-index (v i) x)/amplitude ν (2^(v i))^2) U
    (𝓝 (ringValue ν U v (y-x))) := by
  refine (Harmonic.Pair.subtract W.joint .double h (Harmonic.Spatial.grid_limit W.joint.grows tendsto_const_nhds)
    (Harmonic.Spatial.grid_limit W.joint.grows tendsto_const_nhds)).congr fun i => ?_
  have e : amplitude ν (2^(v i))^2 = Harmonic.Pair.reference ν .double (2^(v i)) :=
    Real.sq_sqrt (Harmonic.Pair.ref_pos W.joint.free .double _).le
  rw [e]
  rfl

/-- The crossed mark at points, up to the product of two arms. -/
theorem crossed_lower_point (h : Function.Injective (Sum.elim ![p,q] ![x,y])) :
    ringValue ν U v (y-x)*(profile ν (U:Filter ι) v .magnetic (y-x)*profile ν (U:Filter ι) v .magnetic (p-q) +
        profile ν (U:Filter ι) v .magnetic (y-q)*profile ν (U:Filter ι) v .magnetic (p-x)) ≤
      value ν (U:Filter ι) v crossLabels (Sum.elim ![p,q] ![x,y])*profile ν (U:Filter ι) v .magnetic (y-x) +
        tripod ν U v x q y*tripod ν U v y p x := by
  have hν := W.joint.free
  have n {j k : Fin 2 ⊕ Fin 2} (hjk : j ≠ k) := h.ne hjk
  have pq : p ≠ q := n (j := .inl 0) (k := .inl 1) (by decide)
  have px : p ≠ x := n (j := .inl 0) (k := .inr 0) (by decide)
  have py : p ≠ y := n (j := .inl 0) (k := .inr 1) (by decide)
  have qx : q ≠ x := n (j := .inl 1) (k := .inr 0) (by decide)
  have qy : q ≠ y := n (j := .inl 1) (k := .inr 1) (by decide)
  have xy : x ≠ y := n (j := .inr 0) (k := .inr 1) (by decide)
  have hf : Function.Injective ![y,p,x,q] := by
    intro j k hjk
    fin_cases j <;> fin_cases k <;> first | rfl | exact absurd hjk (by assumption) | exact absurd hjk.symm (by assumption)
  have h₁ := shortfall_nonpos W hf
  have h₂ : profile ν (U:Filter ι) v .magnetic (y-x)*profile ν (U:Filter ι) v .magnetic (p-q) +
      profile ν (U:Filter ι) v .magnetic (y-q)*profile ν (U:Filter ι) v .magnetic (p-x) ≤
        value ν (U:Filter ι) v fourLabels ![y,p,x,q] := by
    rw [shortfall] at h₁
    exact sub_nonpos.mp h₁
  have hr : 0 ≤ ringValue ν U v (y-x) := (Harmonic.Pair.profile_pos W.joint .double (sub_ne_zero.mpr xy.symm)).le
  refine (mul_le_mul_of_nonneg_left h₂ hr).trans ?_
  have l₁ : Tendsto (fun i => crossed ν (index (v i) y) (index (v i) p) (index (v i) x) (index (v i) q)/axial ν (2^(v i))^2)
      U (𝓝 (value ν (U:Filter ι) v fourLabels ![y,p,x,q])) :=
    (W.joint.point fourLabels hf).congr fun i => by
      change kernel ν (2^(v i)) fourLabels (index (v i) ∘ ![y,p,x,q]) = _
      rw [four_kernel hν]
      rfl
  refine le_of_tendsto_of_tendsto' ((double_limit W xy.symm).mul l₁)
    (((crossed_point W h).mul (magnetic_limit W xy.symm)).add
      ((tripod_limit W qx.symm xy qy).mul (tripod_limit W py.symm xy.symm px))) fun i => ?_
  have hA := Threshold.axial_pos hν (2^(v i))
  have hB := amplitude_pos hν (2^(v i))
  have k := div_le_div_of_nonneg_right (mixed_lower hν (index (v i) y) (index (v i) x) (index (v i) p) (index (v i) q))
    (by positivity : 0 ≤ amplitude ν (2^(v i))^2*axial ν (2^(v i))^2)
  refine le_of_eq_of_le ?_ (k.trans_eq ?_)
  · field_simp
  · field_simp

omit W in
theorem four_injective (h₁ : p ≠ q) (h₂ : p ≠ x) (h₃ : p ≠ y) (h₄ : q ≠ x) (h₅ : q ≠ y) (h₆ : x ≠ y) :
    Function.Injective (Sum.elim ![p,q] ![x,y]) := by
  refine Sum.elim_injective.mpr ⟨two_injective h₁,two_injective h₆,fun j k => ?_⟩
  fin_cases j <;> fin_cases k
  exacts [h₂,h₃,h₄,h₅]

/-- The connected word of a crossed mark is positive if one of its arms vanishes. -/
theorem cross_positive (hb : Leg t b) (h₀ : b ≠ 0) (hx : ‖x‖ < t) (hy : ‖y‖ < t) (hxy : x ≠ y)
    (hz : ∀ p, b p ≠ 0 → tripod ν U v y p x = 0) : 0 < crossValue ν U v b b x y := by
  let G := profile ν (U:Filter ι) v .magnetic
  have hG : 0 < G (y-x) := Harmonic.Pair.profile_pos W.joint .magnetic (sub_ne_zero.mpr hxy.symm)
  have hR : 0 < ringValue ν U v (y-x) := Harmonic.Pair.profile_pos W.joint .double (sub_ne_zero.mpr hxy.symm)
  obtain ⟨M,L,hB⟩ := hb.bump
  have i₁ : Integrable fun X : Fin 2 → Point 2 => b (X 0)*b (X 1)*value ν (U:Filter ι) v crossLabels (Sum.elim X ![x,y]) := by
    refine ((good_cross W hb hb).integrable _ (spots_two hx hy hxy)).congr (.of_forall fun X => ?_)
    simp only [weighted,Fin.prod_univ_two,Sum.elim_inl,Matrix.cons_val_zero,Matrix.cons_val_one]
  have e₁ : gaze ν U v ![b,b] crossLabels ![x,y] =
      ∫ X : Fin 2 → Point 2, b (X 0)*b (X 1)*value ν (U:Filter ι) v crossLabels (Sum.elim X ![x,y]) := by
    refine integral_congr_ae (.of_forall fun X => ?_)
    simp only [weighted,Fin.prod_univ_two,Sum.elim_inl,Matrix.cons_val_zero,Matrix.cons_val_one]
  have i₂ : Integrable fun X : Fin 2 → Point 2 => b (X 0)*b (X 1)*G (X 0-X 1) :=
    (legPair_limit W.joint W.pos.le hb.continuous hb.continuous (Nat.cast_nonneg L) hB.support hB.support).1
  let e := MeasurableEquiv.finTwoArrow (α := Point 2)
  have he : MeasurePreserving e volume (volume.prod volume) := volume_preserving_finTwoArrow (Point 2)
  let P : Point 2 × Point 2 → ℝ := fun p => b p.1*G (p.1-x)*(b p.2*G (p.2-y))
  have hP : Integrable P (volume.prod volume) := (leg_profile W hb hx).1.mul_prod (leg_profile W hb hy).1
  have i₃ : Integrable fun X : Fin 2 → Point 2 => P (X 0,X 1) :=
    (he.integrable_comp_emb e.measurableEmbedding).mpr hP
  have e₃ : ∫ X : Fin 2 → Point 2, P (X 0,X 1) = (gaze ν U v (fun _ : Unit => b) armLabel fun _ => x) *
      gaze ν U v (fun _ : Unit => b) armLabel fun _ => y := by
    rw [(leg_profile W hb hx).2,(leg_profile W hb hy).2,← integral_prod_mul]
    exact he.integral_comp e.measurableEmbedding P
  have hpos := mul_pos hR (mul_pos (leg_pos W hb h₀ hx) (leg_pos W hb h₀ hy))
  rw [← e₃,← integral_const_mul] at hpos
  have hd : ∀ᵐ X : Fin 2 → Point 2, X 0 ≠ X 1 :=
    (he.quasiMeasurePreserving.ae (p := fun p => p.1 ≠ p.2) ae_off_diagonal)
  have key : ∫ X : Fin 2 → Point 2, ringValue ν U v (y-x)*P (X 0,X 1) ≤ crossValue ν U v b b x y*G (y-x) := by
    rw [crossValue,e₁,pairing,← integral_const_mul,← integral_sub i₁ (i₂.const_mul _),← integral_mul_const]
    refine integral_mono_ae (i₃.const_mul _) ((i₁.sub (i₂.const_mul _)).mul_const _) (hd.mono fun X hX => ?_)
    simp only [P]
    by_cases h₁ : b (X 0) = 0
    · simp only [h₁,zero_mul,mul_zero,sub_zero,le_refl]
    by_cases h₂ : b (X 1) = 0
    · simp only [h₂,zero_mul,mul_zero,sub_zero,le_refl]
    have n₁ := leg_ne hb h₁ hx
    have n₂ := leg_ne hb h₁ hy
    have n₃ := leg_ne hb h₂ hx
    have n₄ := leg_ne hb h₂ hy
    have hv : ![X 0,X 1] = X := by funext j; fin_cases j <;> rfl
    have h := crossed_lower_point W (four_injective hX n₁ n₂ n₃ n₄ hxy)
    rw [hz _ h₁,mul_zero,add_zero,hv,← neg_sub (X 1) y,profile_even W.joint] at h
    have h' := mul_le_mul_of_nonneg_left h (mul_nonneg (hb.nonneg (X 0)) (hb.nonneg (X 1)))
    change _ ≤ (b (X 0)*b (X 1)*value ν (U:Filter ι) v crossLabels (Sum.elim X ![x,y])-
      ringValue ν U v (y-x)*(b (X 0)*b (X 1)*G (X 0-X 1)))*G (y-x)
    have g₁ : G (y-x) = profile ν (U:Filter ι) v .magnetic (y-x) := rfl
    have g₂ : G (X 0-X 1) = profile ν (U:Filter ι) v .magnetic (X 0-X 1) := rfl
    have g₃ : G (X 1-y) = profile ν (U:Filter ι) v .magnetic (X 1-y) := rfl
    have g₄ : G (X 0-x) = profile ν (U:Filter ι) v .magnetic (X 0-x) := rfl
    rw [← g₁,← g₂,← g₃,← g₄] at h'
    linarith only [h']
  exact pos_of_mul_pos_left (hpos.trans_le key) hG.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local
end
