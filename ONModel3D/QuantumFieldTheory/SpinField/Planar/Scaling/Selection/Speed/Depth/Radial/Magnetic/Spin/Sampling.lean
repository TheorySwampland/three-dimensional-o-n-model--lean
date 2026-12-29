module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Spin.Sampling.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Spin.Draw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Spin.Source

/-! The two weighted table components use one private draw in each coarse box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Spin

open Filter MeasureTheory Critical Reference Letter.Packet.Field Finset
open Equator.Rigid (normalizedLaw)
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {Q : FieldLaw 2} {Δ : ℝ} {n m : ℕ}

private def table (f : Fin 2 → (↥(box n) → A) → ℝ) (a : Fin 2 → ℕ → Site → ℝ)
    (d : ℝ) (N : ℕ) (i : Site) : (↥(box n) → A) → ℝ :=
  side N ^ (d-3) • ∑ j, a j N i • f j

/-- The characteristic reading of the actual weighted letters. -/
def discrete (q : Letters A) (f : Fin 2 → (↥(box n) → A) → ℝ)
    (a : Fin 2 → ℕ → Site → ℝ) (L : ℕ) (d : ℝ) (N : ℕ) : ℂ :=
  ∫ σ, Complex.exp (Complex.I * ((∑ i ∈ box N, side N ^ (d-3) *
    ∑ j, a j N i * f j (fun k => σ (L • i + k.val)) : ℝ) : ℂ)) ∂q.toMeasure

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] in
private theorem mean_table (W : Reader A) (f : Fin 2 → (↥(box n) → A) → ℝ)
    (a : Fin 2 → ℕ → Site → ℝ) (d : ℝ) (N : ℕ) (i : Site) (ω : Field 2) :
    mean W n (table f a d N i) ω = side N ^ (d-3) * ∑ j, a j N i * mean W n (f j) ω := by
  simp only [mean, table, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, mul_assoc,
    Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] in
private theorem table_norm (f : Fin 2 → (↥(box n) → A) → ℝ) {a : Fin 2 → ℕ → Site → ℝ}
    {B : ℝ} {N : ℕ} {i : Site} (ha : ∀ j, |a j N i| ≤ B) (d : ℝ) :
    ‖table f a d N i‖ ≤ side N ^ (d-3) * (|B| * ∑ j, ‖f j‖) := by
  rw [table, norm_smul_of_nonneg (Real.rpow_nonneg (side_pos N).le _)]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (Real.rpow_nonneg (side_pos N).le _)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right ((ha j).trans (le_abs_self B)) (norm_nonneg _)

private theorem sqrt_volume {N : ℕ} {R : ℝ} (hR : 0 ≤ R) (d : ℝ) :
    √(((box N).card : ℝ) * (side N ^ (d-3) * R)^2) ≤ side N ^ (d-1) * R := by
  have hp := side_pos N
  have hn : 1 ≤ side N := by
    unfold side
    linarith only [Nat.cast_nonneg (α := ℝ) N]
  have hcard : ((box N).card : ℝ) ≤ side N ^ 4 := by
    rw [box_card]
    push_cast
    change side N ^ 3 ≤ side N ^ 4
    exact pow_le_pow_right₀ hn (by decide)
  refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hcard (sq_nonneg _))).trans_eq ?_
  rw [show side N ^ 4 = (side N ^ 2)^2 by ring, ← mul_pow, Real.sqrt_sq (by positivity),
    ← mul_assoc, ← Real.rpow_two, ← Real.rpow_add hp, show 2 + (d-3) = d-1 by ring]

private theorem actual_sum (v : Source Q Δ m A)
    (f : Fin 2 → (↥(box n) → A) → ℝ) (a : Fin 2 → ℕ → Site → ℝ) (L : ℕ) (d : ℝ) (N : ℕ) :
    (fun ω => ∑ j, side N ^ (d-Δ) *
      (weighed v.system ((v.cylinder (f j)).vector v.system).val L (a j) N) ω) =ᵐ[
      (normalizedLaw Q).toMeasure]
    fun ω => ∑ i ∈ box N, mean v.W n (table f a d N i) (Meet.Restart.shift (L • i) ω) := by
  have ht (j : Fin 2) := weighed_ae v.system (v.cylinder (f j)) L (a j) N
  have hb : side N ^ (d-Δ) * side N ^ (Δ-3) = side N ^ (d-3) := by
    rw [← Real.rpow_add (side_pos N), show d-Δ + (Δ-3) = d-3 by ring]
  filter_upwards [ae_all_iff.mpr ht] with ω hω
  simp only [mean_table]
  calc
    _ = ∑ j, side N ^ (d-3) *
        (∑ i ∈ box N, a j N i * mean v.W n (f j) (Meet.Restart.shift (L • i) ω)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hω j, ← mul_assoc, hb]
    _ = _ := by
      simp only [Finset.mul_sum]
      exact Finset.sum_comm

/-- Private letter fluctuations vanish at the common scaling of the two
components when the weight of each coarse site stays bounded. -/
theorem draw_limit (v : Source Q Δ m A) (f : Fin 2 → (↥(box n) → A) → ℝ)
    {L : ℕ} (hL : 2*n < L) (a : Fin 2 → ℕ → Site → ℝ) {B : ℝ}
    (ha : ∀ j N, ∀ i ∈ box N, |a j N i| ≤ B) {d : ℝ} (hd : d < 1) :
    Tendsto (fun N => discrete v.q f a L d N -
      ∫ ω, Complex.exp (Complex.I * ((∑ j, side N ^ (d-Δ) *
        (weighed v.system ((v.cylinder (f j)).vector v.system).val L (a j) N) ω : ℝ) : ℂ))
        ∂(normalizedLaw Q).toMeasure) atTop (𝓝 0) := by
  let R := |B| * ∑ j, ‖f j‖
  have hR : 0 ≤ R := by unfold R; positivity
  have hpow : Tendsto (fun N => side N ^ (d-1) * R) atTop (𝓝 0) := by
    have h := ((tendsto_rpow_neg_atTop (show 0 < 1-d by linarith)).comp side_top).mul_const R
    simpa only [Function.comp_apply, zero_mul, neg_sub] using h
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_) hpow
  let x (i : ↥(box N)) : Site := L • i.val
  let F (i : ↥(box N)) := table f a d N i.val
  have hs : Pairwise (fun i j : ↥(box N) =>
      Disjoint (StatisticalMechanics.move (x i) (box n)) (StatisticalMechanics.move (x j) (box n))) :=
    fun _ _ h => disjoint_lattice_boxes hL (fun he => h (Subtype.ext he))
  have hdraw := draw_characteristic (normalizedLaw Q) v.W v.q v.actual.draw x hs F
  have hletter (σ : Site → A) :
      (∑ i : ↥(box N), F i (fun k => σ (x i + k.val))) =
        ∑ i ∈ box N, side N ^ (d-3) * ∑ j, a j N i * f j (fun k => σ (L • i + k.val)) := by
    simp only [F, x, table, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    rw [← Finset.sum_attach (box N), Finset.attach_eq_univ]
  have hmean (ω : Field 2) :
      (∑ i : ↥(box N), mean v.W n (F i) (Meet.Restart.shift (x i) ω)) =
        ∑ i ∈ box N, mean v.W n (table f a d N i) (Meet.Restart.shift (L • i) ω) := by
    rw [← Finset.sum_attach (box N), Finset.attach_eq_univ]
  have hm : (∫ ω, Complex.exp (Complex.I * ((∑ i : ↥(box N),
      mean v.W n (F i) (Meet.Restart.shift (x i) ω) : ℝ) : ℂ)) ∂(normalizedLaw Q).toMeasure) =
      ∫ ω, Complex.exp (Complex.I * ((∑ j, side N ^ (d-Δ) *
        (weighed v.system ((v.cylinder (f j)).vector v.system).val L (a j) N) ω : ℝ) : ℂ))
        ∂(normalizedLaw Q).toMeasure := by
    apply integral_congr_ae
    filter_upwards [actual_sum v f a L d N] with ω hω
    rw [hmean, ← hω]
  simp only [hletter, hm] at hdraw
  unfold discrete
  refine hdraw.trans ((Real.sqrt_le_sqrt ?_).trans (sqrt_volume hR d))
  calc
    _ ≤ ∑ _i : ↥(box N), (side N ^ (d-3) * R)^2 :=
      Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _)
        (table_norm f (fun j => ha j N i.val i.property) d) 2
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_coe]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Spin
end
