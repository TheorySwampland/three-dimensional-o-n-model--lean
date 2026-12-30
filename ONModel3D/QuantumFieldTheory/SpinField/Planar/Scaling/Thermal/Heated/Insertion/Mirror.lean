module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Truncation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.PairBound
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Unit.Power
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Selection
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell

/-! One bond of the row paired with its mirror image. The compact table at
the scale of the distance has a small dose, where the covariance of the
pair is bounded in the critical thermal unit. The difference between the
table and the row is the truncation error of a separated word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion

open Critical Finset MeasureTheory Filter StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (betaChi)
open Stress
open Stress.Fixed hiding gibbsAverage gibbsAverage_finite
open Stress.Fixed.Shell (mirror)
open Detect (Row gibbsAverage freeCube prediction)
open Dose.Prediction (Clear)
open Exterior.Forest (Spaced)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open QFTInfra.Lattice.MaximalCorrelation (axisReflection)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

/-- One bond at the origin centered in a given state. -/
def centered (μ : ProbabilityMeasure (SpinConfiguration 2)) (d : Fin 3) : Observable :=
  fun σ => bondValue 2 (0,d) σ - ∫ τ, bondValue 2 (0,d) τ ∂μ.toMeasure

theorem centered_continuous (μ : ProbabilityMeasure (SpinConfiguration 2)) (d : Fin 3) :
    Continuous (centered μ d) := (bondValue 2 (0,d)).continuous.sub continuous_const

theorem centered_depends (μ : ProbabilityMeasure (SpinConfiguration 2)) (d : Fin 3) :
    DependsOn (centered μ d) (box 1 : Set Site) := by
  intro σ τ he
  have h₀ : (0 : Site) ∈ box 1 := mem_box_norm.mpr (by rw [norm_zero]; positivity)
  have h₁ : target (0,d) ∈ box 1 := (Pressure.step_mem_box_succ
    (show (0:Site) ∈ box 0 by rw [mem_box_norm,norm_zero,Nat.cast_zero]) d).1
  simp only [centered,bondValue_apply,he 0 h₀,he _ h₁]

theorem centered_bound (μ : ProbabilityMeasure (SpinConfiguration 2)) (d : Fin 3)
    (σ : SpinConfiguration 2) : |centered μ d σ| ≤ 2 := by
  have h : |∫ τ, bondValue 2 (0,d) τ ∂μ.toMeasure| ≤ 1 := by
    simpa only [Real.norm_eq_abs,probReal_univ,mul_one] using
      norm_integral_le_of_norm_le_const (μ := μ.toMeasure) (f := bondValue 2 (0,d)) (C := 1)
        (.of_forall fun τ => (Real.norm_eq_abs _).trans_le (abs_bondValue_le _ τ))
  exact (abs_sub _ _).trans ((add_le_add (abs_bondValue_le _ σ) h).trans_eq one_add_one_eq_two)

theorem centered_mean (μ : ProbabilityMeasure (SpinConfiguration 2)) (d : Fin 3) :
    ∫ σ, centered μ d σ ∂μ.toMeasure = 0 := by
  unfold centered
  rw [integral_sub ((bondValue 2 (0,d)).continuous.integrable_of_hasCompactSupport
    (.of_compactSpace _)) (integrable_const _),integral_const,probReal_univ,one_smul,sub_self]

/-- Upper powers of the critical thermal unit toward smaller radii. -/
theorem unit_ratio {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}
    (hν : IsFreeBoundaryState betaChi ν) (hp : p ≠ 0) (hb : Bond.Recovers ν hS p) :
    ∃ a C : ℝ, 1 < a ∧ a < 11/4 ∧ 1 ≤ C ∧ ∀ r R : ℕ, 0 < r → r ≤ R →
      Unit.p ν r ≤ C * ((R:ℝ)/r)^a * Unit.p ν R := by
  obtain ⟨a,c,ha,ha',hc,h⟩ := (hb.onClusters hν hp).lower_power hν hS hp fun _ h => h.2
  refine ⟨a,max 1 c⁻¹,ha,ha',le_max_left _ _,fun r R hr hR => ?_⟩
  have hr' : (0:ℝ) < r := Nat.cast_pos.mpr hr
  have hR' : (0:ℝ) < R := hr'.trans_le (Nat.cast_le.mpr hR)
  have hh := h r R hr hR
  have hi : ((R:ℝ)/r)^a = (((r:ℝ)/R)^a)⁻¹ := by
    rw [← Real.inv_rpow (by positivity),inv_div]
  have hx : 0 < ((r:ℝ)/R)^a := by positivity
  have hp' := Unit.p_nonneg ν R
  calc
    _ ≤ c⁻¹ * (((r:ℝ)/R)^a)⁻¹ * Unit.p ν R := by
      rw [← mul_inv,le_inv_mul_iff₀ (by positivity)]
      exact hh
    _ ≤ _ := by
      rw [hi]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (inv_pos.mpr hx).le) hp'

theorem Interior.mono {b C : ℝ} {V W : Finset Site} {μ : ProbabilityMeasure (SpinConfiguration 2)}
    (h : Interior b V C μ) (hW : W ⊆ V) : Interior b W C μ :=
  ⟨fun Λ hΛ => h.update Λ (hΛ.trans hW),
    fun _ _ z r hr hz hV => h.product z r hr hz fun i => (hV i).trans hW⟩

theorem affine_covariance (τ : ProbabilityMeasure (SpinConfiguration 2))
    {X Y : Observable} (hX : Continuous X) (hY : Continuous Y) (k l a : ℝ) :
    (∫ σ, (a * (k - X σ)) * (a * (l - Y σ)) ∂τ.toMeasure) -
        (∫ σ, a * (k - X σ) ∂τ.toMeasure) * ∫ σ, a * (l - Y σ) ∂τ.toMeasure =
      a^2 * ((∫ σ, X σ * Y σ ∂τ.toMeasure) - (∫ σ, X σ ∂τ.toMeasure) * ∫ σ, Y σ ∂τ.toMeasure) := by
  have hi {Z : Observable} (hZ : Continuous Z) : Integrable Z τ.toMeasure :=
    hZ.integrable_of_hasCompactSupport (.of_compactSpace _)
  have he (σ) : (a * (k - X σ)) * (a * (l - Y σ)) =
      a^2 * (X σ * Y σ) + (a^2 * k * l - a^2 * l * X σ - a^2 * k * Y σ) := by ring
  simp only [he]
  have hc (c : ℝ) : Integrable (fun _ : SpinConfiguration 2 => c) τ.toMeasure := integrable_const _
  have h₁ : Integrable (fun σ => a^2 * (X σ * Y σ)) τ.toMeasure := (hi (hX.mul hY)).const_mul _
  have h₂ : Integrable (fun σ => a^2 * l * X σ) τ.toMeasure := (hi hX).const_mul _
  have h₃ : Integrable (fun σ => a^2 * k * Y σ) τ.toMeasure := (hi hY).const_mul _
  have h₄ : Integrable (fun σ => a^2 * k * l - a^2 * l * X σ) τ.toMeasure := (hc _).sub h₂
  have h₅ : Integrable (fun σ => a^2 * k * l - a^2 * l * X σ - a^2 * k * Y σ) τ.toMeasure :=
    h₄.sub h₃
  rw [integral_add h₁ h₅,integral_sub h₄ h₃,integral_sub (hc _) h₂]
  simp only [integral_const_mul,integral_const,probReal_univ,one_smul]
  rw [integral_sub (hc _) (hi hX),integral_sub (hc _) (hi hY)]
  simp only [integral_const,probReal_univ,one_smul]
  ring

/-- The two ends of the pair. A bond along the reflected axis turns over. -/
def far (d : Fin 3) (h : ℕ) : Fin 2 → Site :=
  ![0,Pi.single 2 (if d = 2 then 2 * h - 1 else 2 * h : ℤ)]

theorem mirror_square (μ : ProbabilityMeasure (SpinConfiguration 2)) (d : Fin 3) (h : ℕ)
    (σ : SpinConfiguration 2) :
    centered μ d (σ ∘ axisReflection 2 (2 * h)) = centered μ d (moveSpin (far d h 1) σ) := by
  have h₀ : axisReflection 2 (2 * h) (0 : Site) = Pi.single 2 (2 * h : ℤ) := by
    funext i
    by_cases hi : i = 2
    · subst i; simp [axisReflection]
    simp [axisReflection,hi]
  by_cases hd : d = 2
  · subst hd
    have h₁ : axisReflection 2 (2 * h) (Pi.single 2 1 : Site) = Pi.single 2 (2 * h - 1 : ℤ) := by
      funext i
      by_cases hi : i = 2
      · subst i; simp [axisReflection]
      simp [axisReflection,hi]
    have h₂ : (Pi.single 2 (2 * h - 1 : ℤ) : Site) + Pi.single 2 1 = Pi.single 2 (2 * h : ℤ) := by
      rw [← Pi.single_add]
      congr 1
      ring
    simp only [centered,bondValue_apply,target,Function.comp_apply,moveSpin,far,zero_add,add_zero,
      Matrix.cons_val_one,Matrix.cons_val_fin_one,h₀,h₁,ite_eq_left,h₂]
    rw [real_inner_comm]
  have h₁ : axisReflection 2 (2 * h) (Pi.single d 1 : Site) =
      Pi.single 2 (2 * h : ℤ) + Pi.single d 1 := by
    funext i
    by_cases hi : i = 2
    · subst i; simp [axisReflection,Pi.single_eq_of_ne (Ne.symm hd)]
    simp [axisReflection,hi]
  simp only [centered,bondValue_apply,target,Function.comp_apply,moveSpin,far,zero_add,add_zero,
    Matrix.cons_val_one,Matrix.cons_val_fin_one,h₀,h₁,ite_eq_right hd]

/-- The conclusions of `truncate` for fixed constants. -/
def Truncates (C D : ℝ) : Prop :=
  (∀ (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration 2)), Row β ν →
    ∀ V, Interior β V C ν) ∧
  (∀ (ν : ProbabilityMeasure (SpinConfiguration 2)), IsFreeBoundaryState betaChi ν →
    ∀ (T : ℕ → ℝ) (M R : ℕ) (t : ℝ), temperature betaChi T R t ∈ Set.Icc 0 betaChi →
      Interior (temperature betaChi T R t) (box (M*R)) C (Dose.table ν T M R t)) ∧
  ∀ (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration 2)), Row β ν →
    ∀ (μ : ProbabilityMeasure (SpinConfiguration 2)) (R L : ℕ), Interior β (box (4*L)) C μ →
    1 ≤ R → 2 * R ≤ L → ∀ {I : Type} [Fintype I] [DecidableEq I] (z : I → Site)
      (r : I → ℕ) (F : I → Observable) (A : I → ℝ), Clear z r univ →
      (∀ i, move (z i) (box (4 * r i)) ⊆ box R) → (∀ i, Factor β (F i) (r i) (A i)) →
      |(∫ σ, ∏ i, F i (moveSpin (z i) σ) ∂μ.toMeasure) -
        ∫ σ, ∏ i, F i (moveSpin (z i) σ) ∂ν.toMeasure| ≤
        D * (((R : ℝ) / L)^(1/2 : ℝ) * ∏ i, C * A i)

theorem truncates : ∃ C D : ℝ, 1 ≤ C ∧ 0 < D ∧ Truncates C D := truncate

/-- Heated at the scale n, the dose at a small scale is small. -/
theorem small_dose {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}
    (hν : IsFreeBoundaryState betaChi ν) (hp : p ≠ 0) (hb : Bond.Recovers ν hS p)
    {L δ : ℝ} (hL : 0 ≤ L) (hδ : 0 < δ) : ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 ∧ ∀ m n : ℕ, 0 < m →
      (m:ℝ) ≤ κ * n → ∀ t ∈ Set.Icc 0 L,
        t * (Unit.T ν m / Unit.T ν n) ∈ Set.Icc 0 δ ∧
        temperature betaChi (Unit.T ν) m (t * (Unit.T ν m / Unit.T ν n)) =
          temperature betaChi (Unit.T ν) n t := by
  obtain ⟨a,C,_,ha,hC,h⟩ := unit_ratio hν hp hb
  have ha' : 0 < 3 - a := by linarith only [ha]
  let y := δ / ((L+1) * C)
  have hy : 0 < y := by unfold y; positivity
  let κ := min 1 (y ^ (3-a)⁻¹)
  have hκ : 0 < κ := lt_min zero_lt_one (by positivity)
  refine ⟨κ,hκ,min_le_left _ _,fun m n hm hmn t ht => ?_⟩
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hn' : (0:ℝ) < n := by
    by_contra! hn
    have := mul_nonpos_of_nonneg_of_nonpos hκ.le hn
    linarith only [hmn,hm',this]
  have hle : m ≤ n := Nat.cast_le.mp (hmn.trans
    (mul_le_of_le_one_left hn'.le (min_le_left _ _)))
  have hTm := Unit.T_pos hν hm
  have hTn := Unit.T_pos hν (Nat.cast_pos.mp hn')
  have hpn := Unit.p_pos hν n
  have hratio : Unit.T ν m / Unit.T ν n ≤ C * ((m:ℝ)/n)^(3-a) := by
    rw [Unit.T,Unit.T,div_le_iff₀ (by positivity)]
    have hh := mul_le_mul_of_nonneg_left (h m n hm hle) (by positivity : (0:ℝ) ≤ (m:ℝ)^3)
    refine hh.trans_eq ?_
    have hi : ((n:ℝ)/m)^a = (((m:ℝ)/n)^a)⁻¹ := by
      rw [← Real.inv_rpow (by positivity),inv_div]
    have hs : ((m:ℝ)/n)^(3-a) = ((m:ℝ)/n)^3 / ((m:ℝ)/n)^a := by
      have he := Real.rpow_sub (div_pos hm' hn') ((3:ℕ):ℝ) a
      rw [Real.rpow_natCast] at he
      exact_mod_cast he
    have hx : 0 < ((m:ℝ)/n)^a := by positivity
    rw [hi,hs,div_pow]
    field_simp
  have hsmall : ((m:ℝ)/n)^(3-a) ≤ y := by
    have h₁ : (m:ℝ)/n ≤ y ^ (3-a)⁻¹ := ((div_le_iff₀ hn').mpr hmn).trans (min_le_right _ _)
    refine (Real.rpow_le_rpow (by positivity) h₁ ha'.le).trans_eq ?_
    exact Real.rpow_inv_rpow hy.le ha'.ne'
  refine ⟨⟨mul_nonneg ht.1 (by positivity),?_⟩,?_⟩
  · have hq := hratio.trans (mul_le_mul_of_nonneg_left hsmall (zero_le_one.trans hC))
    refine (mul_le_mul ht.2 hq (by positivity) hL).trans ?_
    unfold y
    rw [← mul_assoc,mul_div_assoc',div_le_iff₀ (by positivity)]
    nlinarith only [hδ,hC,hL,mul_pos hδ (zero_lt_one.trans_le hC)]
  unfold temperature
  congr 1
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion
end
