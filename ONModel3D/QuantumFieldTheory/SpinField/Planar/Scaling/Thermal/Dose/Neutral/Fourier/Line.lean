module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Fourier.Projection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Dipole.Law

/-! All projected neutral two-leg words lie on the same line.
Shrink both endpoints into a common translation chart, then undo
the shrinkage by the actual energy of the state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Fourier

open Critical QFTInfra.Foundation QFTInfra.CFT Filter MeasureTheory Stress
open Critical.Interaction hiding radius
open Stress.Insertion.Radial
open Stress.Geometry
open Leg (Magnetic Geometry)
open Uniqueness.Rank.Radial hiding step
open Crossing (Spectrum)
open scoped Topology InnerProductSpace

variable {K : Kernel 2} {Δ d : ℝ} {m k : ℕ}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Q : FieldLaw 2} {μ : Spectrum}

open NonGaussian.Pairing (WordBound)

variable {p : Config 2 2} {v w : Point 2} {q : Fin 2 → Bool} {L : Bond.Line Q}
    {e : ℝ} (r : Bond.Radial Q Δ μ) (h : Geometry r.K Δ)
    (hw : WordBound Q) (hd : L.Dimension e) (hu : L.Dominates μ)
    {x : Magnetic r.K Δ} (hx : Eigen (magneticExtension r.K) Δ d x)
    (hc : ⟪x,Dipole.vacuum r.K Δ⟫_ℝ = 0) (hl : d ≤ e)

theorem shrink (v w : Point 2) : ∃ s, UnitRadius s ∧ radius (s • v) < 1/3 ∧ ‖s • w‖ < 1/3 := by
  let A := 3 * (radius v + ‖w‖ + 1)
  have h₀ : 0 ≤ radius v := Real.sqrt_nonneg _
  have h₁ := norm_nonneg w
  have hA : 1 ≤ A := by unfold A; linarith only [h₀,h₁]
  have hp : 0 < A := zero_lt_one.trans_le hA
  refine ⟨A⁻¹,⟨inv_pos.mpr hp,inv_le_one_of_one_le₀ hA⟩,?_,?_⟩
  · rw [radius_smul (inv_pos.mpr hp).le,inv_mul_lt_iff₀ hp]
    unfold A
    linarith only [h₁]
  rw [norm_smul_of_nonneg (inv_pos.mpr hp).le,inv_mul_lt_iff₀ hp]
  unfold A
  linarith only [h₀]

theorem middle (hp : Good p) :
    ∃ v w : Point 2, v ≠ 0 ∧ p = ![v+w,-v+w] := by
  let v := (1/2:ℝ) • (p 0 - p 1)
  let w := (1/2:ℝ) • (p 0 + p 1)
  refine ⟨v,w,smul_ne_zero (by norm_num) (sub_ne_zero.mpr (hp.1.ne (by decide))),?_⟩
  funext i
  fin_cases i
  · change p 0 = v+w
    unfold v w
    module
  · change p 1 = -v+w
    unfold v w
    module

include h hw hd hu hx hc hl

theorem near (hq : charge q = 0) (hv : v ≠ 0) (hv' : radius v < 1/3) (hs : ‖w‖ < 1/3)
    (hp : Good (![v+w,-v+w] : Config 2 2)) :
    ⟪x,cosine r.K Δ ![v+w,-v+w] q⟫_ℝ =
      (2 * (2 * radius v)^(d-2*Δ)) * ⟪x,Dipole.base r.K Δ⟫_ℝ := by
  have hh := Dipole.translated_pair r h hw hd hu hx hl hv hv' hs (by
    rwa [show Dipole.shift ![v,-v] w = ![v+w,-v+w] by funext j; fin_cases j <;> rfl])
  rw [Dipole.pairAt,Dipole.traceAt,inner_sub_right,hc,sub_zero,real_inner_smul_right,
    add_sub_add_right_eq_sub,radius_antipodal] at hh
  have hp' := mul_pos zero_lt_two (radius_pos hv)
  rw [two hq,Real.rpow_sub hp']
  field_simp
  linarith only [hh]

theorem response (hp : Good p) (hq : charge q = 0) :
    ⟪x,cosine r.K Δ p q⟫_ℝ =
      (2 * radius (p 0 - p 1)^(d-2*Δ)) * ⟪x,Dipole.base r.K Δ⟫_ℝ := by
  obtain ⟨v,w,hv,rfl⟩ := middle hp
  obtain ⟨s,hs,hv',hw'⟩ := shrink v w
  have he : s • (![v+w,-v+w] : Config 2 2) = ![s • v + s • w,-(s • v) + s • w] := by
    funext j
    fin_cases j <;> simp [smul_add]
  have hg := hp.shrink hs.1 hs.2
  rw [he] at hg
  have ht := flow_symm h.conformal h.bounded hs x (cosine r.K Δ ![v+w,-v+w] q)
  rw [hx _ hs,real_inner_smul_left,flow_cosine h hs hp,real_inner_smul_right,he,
    near r h hw hd hu hx hc hl hq (smul_ne_zero hs.1.ne' hv) hv' hw' hg,
    radius_smul hs.1.le,mul_left_comm (2:ℝ) s,
    Real.mul_rpow hs.1.le (mul_pos zero_lt_two (radius_pos hv)).le,
    Real.rpow_sub hs.1] at ht
  norm_num only [Nat.cast_ofNat] at ht
  simp only [Matrix.cons_val_zero,Matrix.cons_val_one,add_sub_add_right_eq_sub,radius_antipodal]
  apply mul_left_cancel₀ (Real.rpow_pos_of_pos hs.1 d).ne'
  rw [ht]
  have ht' := Real.rpow_pos_of_pos hs.1 (2*Δ)
  field_simp

omit hx hc in
theorem initial [FiniteDimensional ℝ E] (J : E →ₗᵢ[ℝ] Magnetic r.K Δ)
    (he : ∀ x, Eigen (magneticExtension r.K) Δ d (J x))
    (hv : ∀ x, ⟪J x,Dipole.vacuum r.K Δ⟫_ℝ = 0) (a : Label 0) :
    Label.project J 0 a =
      (2 * radius (a.p 0 - a.p 1)^(d-2*Δ)) • Dipole.source J := by
  refine ext_inner_left ℝ fun x => ?_
  rw [Label.project_test,real_inner_smul_right,Dipole.source_test]
  exact response r h hw hd hu (he x) (hv x) hl a.good a.neutral

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Neutral.Fourier
end
