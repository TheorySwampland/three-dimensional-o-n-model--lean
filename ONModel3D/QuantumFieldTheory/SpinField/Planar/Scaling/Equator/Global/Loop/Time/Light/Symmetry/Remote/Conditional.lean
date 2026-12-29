module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Symmetry.Group
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Symmetry.Partition.Variance
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Symmetry.Partition.Variance
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Symmetry.Remote
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Symmetry.Remote.Projection
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Symmetry.Window
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Conditional vacuum states on a distant projection partition -/

public section
noncomputable section

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Symmetry

open Filter ContinuousLinearMap
open scoped InnerProductSpace
open Lower.Contact (openSquare)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {Ω : H} {M : Set ℂ → VonNeumannAlgebra H}

private theorem norm_of_re_bound {D : VonNeumannAlgebra H} (f : (H →L[ℂ] H) → ℂ)
    (h0 : f 0 = 0) (hlin : ∀ (c : ℂ) X, f (c • X) = c * f X)
    {e : ℝ} (he : 0 ≤ e)
    (hbound : ∀ X ∈ D, ‖X‖ ≤ 1 → (f X).re ≤ e)
    (A : H →L[ℂ] H) (hA : A ∈ D) : ‖f A‖ ≤ e * ‖A‖ := by
  by_cases hz : f A = 0
  · simpa only [hz, norm_zero] using mul_nonneg he (norm_nonneg A)
  have hA₀ : A ≠ 0 := fun h => hz (h.symm ▸ h0)
  have hna := norm_ne_zero_iff.mpr hA₀
  have hnz := norm_ne_zero_iff.mpr hz
  let z := f A
  let c := star z / ((‖z‖ * ‖A‖ : ℝ) : ℂ)
  have hnorm : ‖c • A‖ ≤ 1 := by
    simp only [c, norm_smul, norm_div, norm_star, Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg (norm_nonneg z) (norm_nonneg A))]
    have h : ‖z‖ / (‖z‖ * ‖A‖) * ‖A‖ = 1 := by field_simp [show ‖z‖ ≠ 0 from hnz,hna]
    rw [h]
  have hre : (f (c • A)).re = ‖f A‖ / ‖A‖ := by
    rw [hlin]
    change (star z / (↑(‖z‖ * ‖A‖) : ℂ) * z).re = ‖z‖ / ‖A‖
    rw [div_mul_eq_mul_div, Complex.star_def, Complex.conj_mul',
      ← Complex.ofReal_pow, ← Complex.ofReal_div, Complex.ofReal_re]
    field_simp [show ‖z‖ ≠ 0 from hnz,hna]
  have hb := hbound (c • A) (D.toStarSubalgebra.smul_mem hA c) hnorm
  rw [hre, div_le_iff₀ (norm_pos_iff.mpr hA₀)] at hb
  exact hb

/-- Remote conditional states differ from the vacuum by errors whose
probability-weighted sum tends to zero uniformly over the partition. -/
theorem conditional (ha : Ambient Ω M) {D : Set ℂ} (ho : IsOpen D) (hn : D.Nonempty)
    (hb : Bornology.IsBounded D) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ r : ℝ in atTop, ∀ T : VonNeumannAlgebra H, T ≤ (M (openSquare 0 r)).commutant →
      ∀ p : Partition T, ∃ e : p.I → ℝ, (∀ i, 0 ≤ e i) ∧
        (∑ i, ‖p.proj i Ω‖^2 * e i) ≤ ε ∧
        ∀ i, p.proj i Ω ≠ 0 → ∀ A ∈ M D,
          ‖⟪p.state Ω i,A (p.state Ω i)⟫_ℂ - ⟪Ω,A Ω⟫_ℂ‖ ≤ e i * ‖A‖ := by
  filter_upwards [remote_pair ha.norm ha.generated ha.scalar ha.spatial ho hn hb (half_pos hε),
    eventually_square hb] with r hr hs T hT p
  have hDT : M D ≤ T.commutant := by
    intro X hX
    apply VonNeumannAlgebra.mem_commutant_iff.mpr
    intro Y hY
    exact (VonNeumannAlgebra.mem_commutant_iff.mp (hT hY) X (ha.generated.mono hs hX)).symm
  let f (i : p.I) (A : H →L[ℂ] H) :=
    ⟪p.state Ω i,A (p.state Ω i)⟫_ℂ - ⟪Ω,A Ω⟫_ℂ
  have hf0 (i : p.I) : f i 0 = 0 := by simp [f]
  have hf (i : p.I) (c : ℂ) (A : H →L[ℂ] H) : f i (c • A) = c * f i A := by
    simp only [f,smul_apply,inner_smul_right,mul_sub]
  let S (i : p.I) : Set ℝ := {v | ∃ A ∈ M D, ‖A‖ ≤ 1 ∧ (f i A).re = v}
  let e (i : p.I) := sSup (S i)
  have hzero (i : p.I) : 0 ∈ S i :=
    ⟨0,zero_mem _,by simp,by rw [hf0]; rfl⟩
  have hstate (i : p.I) : ‖p.state Ω i‖ ≤ 1 := by
    by_cases hi : p.proj i Ω ≠ 0
    · exact (p.state_norm Ω hi).le
    · have h : p.proj i Ω = 0 := Classical.not_not.mp hi
      simp [Partition.state,h]
  have hBdd (i : p.I) : BddAbove (S i) := by
    refine ⟨2,?_⟩
    rintro _ ⟨A,hA,hAn,rfl⟩
    have hmatrix (x : H) (hx : ‖x‖ ≤ 1) : ‖⟪x,A x⟫_ℂ‖ ≤ 1 := by
      have hAx := (A.le_of_opNorm_le hAn x).trans (by simpa only [one_mul] using hx)
      exact (norm_inner_le_norm _ _).trans ((mul_le_of_le_one_right (norm_nonneg x) hAx).trans hx)
    exact (Complex.re_le_norm _).trans ((norm_sub_le _ _).trans
      (by simpa only [one_add_one_eq_two] using add_le_add (hmatrix _ (hstate i)) (hmatrix _ ha.norm.le)))
  have he₀ (i : p.I) : 0 ≤ e i := le_csSup (hBdd i) (hzero i)
  have happrox (i : p.I) : ∃ B ∈ M D, ‖B‖ ≤ 1 ∧ e i - ε/2 < (f i B).re := by
    obtain ⟨v,hv,hlt⟩ := exists_lt_of_lt_csSup ⟨0,hzero i⟩ (sub_lt_self (e i) (half_pos hε))
    obtain ⟨B,hB,hBn,rfl⟩ := hv
    exact ⟨B,hB,hBn,hlt⟩
  choose B hB hBn hBe using happrox
  let w (i : p.I) := ‖p.proj i Ω‖^2
  have hw (i : p.I) : 0 ≤ w i := sq_nonneg _
  have hsum : ∑ i, w i = 1 := by
    dsimp only [w]
    rw [projection_sum_norm_sq p.proj p.star p.orth p.sum Ω, ha.norm, one_pow]
  have hremote := hr p.proj (fun i => hT (p.mem i)) p.star p.orth p.sum B hB hBn
  have hmean : (∑ i, ((w i : ℝ) : ℂ) * f i (B i)) =
      ∑ i, (⟪Ω,p.proj i (B i Ω)⟫_ℂ - (‖p.proj i Ω‖ : ℂ)^2 * ⟪Ω,B i Ω⟫_ℂ) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [f]
    rw [show ((w i : ℝ) : ℂ) = (‖p.proj i Ω‖ : ℂ)^2 from Complex.ofReal_pow _ _,
      mul_sub,p.mean Ω hDT B hB i]
  have hre : ∑ i, w i * (f i (B i)).re ≤ ε/2 := by
    rw [← hmean] at hremote
    have he := (Complex.re_le_norm _).trans hremote
    simpa only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] using he
  refine ⟨e, he₀, ?_, ?_⟩
  · calc
      ∑ i, w i * e i ≤ ∑ i, w i * ((f i (B i)).re+ε/2) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (by linarith only [hBe i]) (hw i)
      _ = (∑ i, w i * (f i (B i)).re)+ε/2 := by
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hsum, one_mul]
      _ ≤ ε := by linarith only [hre]
  · intro i _ A hA
    exact norm_of_re_bound (f i) (hf0 i) (hf i) (he₀ i)
      (fun X hX hXn => le_csSup (hBdd i) ⟨X,hX,hXn,rfl⟩) A hA

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Symmetry
end
