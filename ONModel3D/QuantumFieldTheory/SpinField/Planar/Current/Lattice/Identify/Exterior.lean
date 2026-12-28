module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify.Recover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify.Array
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Resample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Lattice

/-!
# Magnetic tests above the plane and cubes below it

At spacing a the averaging cube has about 1/(24a) sites in each
direction and its center is about 2/a sites below the plane. It fits
strictly in the reference cube of the magnetic record.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify

open Critical Critical.Interaction NonGaussian Scaling Filter MeasureTheory Recovery
open Stress.Fixed (Observable IsBoundedObservable prediction)
open Stress.Fixed.Sphere (Below mirrorSquare)
open QFTInfra.Lattice.MaximalCorrelation (axisReflection)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {q : Field 2 → ℝ} {a : Spacing}
    {X Y F : Observable} {B e : ℝ}

/-- A continuous magnetic test which only reads spins above the plane. -/
structure Upper (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : LatticeFamily)
    (z : Spacing → Spacing) (q : Field 2 → ℝ) : Prop where
  continuous : Continuous q
  bounded : ∀ a, IsBoundedObservable (q ∘ sampled z S a)
  above : ∀ a, ∃ A : Set Site, A.Finite ∧ A ⊆ {x | 0 ≤ 2 * x 0} ∧ DependsOn (q ∘ sampled z S a) A
  square : ∃ B : ℝ, ∀ᶠ a : Spacing in atBot, (∫ σ, q (sampled z S a σ) ^ 2 ∂ν.toMeasure) ≤ B

def cubeSize (a : Spacing) : ℕ := ⌊1 / (24 * a.val)⌋₊

def depth (a : Spacing) : ℕ := ⌊2 / a.val⌋₊

theorem cubeSize_grows : Tendsto cubeSize atBot atTop := by
  have h : Tendsto (fun a : Spacing => 1 / (24 * a.val)) atBot atTop := by
    have h₁ : Tendsto (fun a : Spacing => 24 * a.val) atBot (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using tendsto_spacing_zero.const_mul 24, ?_⟩
      exact .of_forall fun a => mul_pos (by norm_num) a.property
    refine h₁.inv_tendsto_nhdsGT_zero.congr fun a => ?_
    rw [Pi.inv_apply, one_div]
  exact tendsto_nat_floor_atTop.comp h

theorem cubeSize_mul (a : Spacing) : a.val * (cubeSize a : ℝ) ≤ 1 / 24 := by
  have ha : 0 < a.val := a.property
  have h : (cubeSize a : ℝ) ≤ 1 / (24 * a.val) := Nat.floor_le (by positivity)
  refine (mul_le_mul_of_nonneg_left h ha.le).trans_eq ?_
  field_simp

theorem depth_mul (a : Spacing) : a.val * (depth a : ℝ) ≤ 2 ∧ 2 - a.val < a.val * (depth a : ℝ) := by
  have ha : 0 < a.val := a.property
  have h : (depth a : ℝ) ≤ 2 / a.val := Nat.floor_le (by positivity)
  have h' : 2 / a.val < (depth a : ℝ) + 1 := Nat.lt_floor_add_one _
  constructor
  · refine (mul_le_mul_of_nonneg_left h ha.le).trans_eq ?_
    field_simp
  · have := mul_lt_mul_of_pos_left h' ha
    rw [mul_div_cancel₀ _ ha.ne'] at this
    linarith

theorem depth_large (ha : a.val < 1) : 24 * cubeSize a < depth a := by
  have ha₀ : 0 < a.val := a.property
  have h₁ := cubeSize_mul a
  have h₂ := (depth_mul a).2
  have h : a.val * (24 * (cubeSize a : ℝ)) < a.val * (depth a : ℝ) := by linarith
  exact_mod_cast lt_of_mul_lt_mul_left h ha₀.le

theorem place_local (ha : a.val < 1 / 2)
    (hY : DependsOn Y (box (3 * cubeSize a) : Set Site)) :
    DependsOn (place (depth a) Y) (location a ⁻¹' cube) := by
  intro σ τ h
  refine hY fun u hu => h (below (depth a) + u) ?_
  have ha₀ : 0 < a.val := a.property
  have hs := cubeSize_mul a
  obtain ⟨hd, hd'⟩ := depth_mul a
  have hb (i : Fin 3) : |a.val * (u i : ℝ)| ≤ 1 / 8 := by
    have hi := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hu i)
    have h₁ : |(u i : ℝ)| ≤ 3 * (cubeSize a : ℝ) := by
      rw [abs_le]
      constructor
      · have := hi.1
        push_cast at this
        exact_mod_cast this
      · have := hi.2
        push_cast at this
        exact_mod_cast this
    rw [abs_mul, abs_of_pos ha₀]
    refine (mul_le_mul_of_nonneg_left h₁ ha₀.le).trans ?_
    linarith
  have h₀ := abs_le.mp (hb 0)
  change -3 < a.val * ((below (depth a) + u) 0 : ℝ) ∧ a.val * ((below (depth a) + u) 0 : ℝ) < -1 ∧
    |a.val * ((below (depth a) + u) 1 : ℝ)| < 1 ∧ |a.val * ((below (depth a) + u) 2 : ℝ)| < 1
  have e₀ : ((below (depth a) + u) 0 : ℝ) = -(depth a : ℝ) + u 0 := by simp [below]
  have e₁ : (below (depth a) + u) 1 = u 1 := by simp [below]
  have e₂ : (below (depth a) + u) 2 = u 2 := by simp [below]
  rw [e₀, e₁, e₂, mul_add, mul_neg]
  exact ⟨by linarith, by linarith, (hb 1).trans_lt (by norm_num), (hb 2).trans_lt (by norm_num)⟩

theorem below_cube (hX : IsBoundedObservable X) (hx : DependsOn X (location a ⁻¹' cube)) :
    Below 0 X := by
  have ha₀ : 0 < a.val := a.property
  refine ⟨hX, location a ⁻¹' cube, ?_, ?_, hx⟩
  · refine (box ⌈3 / a.val⌉₊).finite_toSet.subset fun x h => ?_
    obtain ⟨h₁, h₂, h₃, h₄⟩ := h
    have hb (i : Fin 3) (hi : |a.val * (x i : ℝ)| ≤ 3) : x i ∈ Finset.Icc (-(⌈3 / a.val⌉₊ : ℤ))
        (⌈3 / a.val⌉₊ : ℤ) := by
      rw [abs_mul, abs_of_pos ha₀, mul_comm, ← le_div_iff₀ ha₀] at hi
      have h' := abs_le.mp (hi.trans (Nat.le_ceil (3 / a.val)))
      exact Finset.mem_Icc.mpr ⟨by exact_mod_cast h'.1, by exact_mod_cast h'.2⟩
    refine Fintype.mem_piFinset.mpr fun i => ?_
    fin_cases i
    · exact hb 0 (abs_le.mpr ⟨h₁.le, h₂.le.trans (by norm_num)⟩)
    · exact hb 1 (h₃.le.trans (by norm_num))
    · exact hb 2 (h₄.le.trans (by norm_num))
  · intro x h
    have h₂ : a.val * (x 0 : ℝ) < -1 := h.2.1
    have h₃ : (x 0 : ℝ) < 0 := by
      by_contra hn
      have := mul_nonneg ha₀.le (not_lt.mp hn)
      linarith
    have h₄ : x 0 < 0 := by exact_mod_cast h₃
    change 2 * x 0 ≤ 0
    omega

theorem square_le (hν : IsFreeBoundaryState betaChi ν) (hF : IsBoundedObservable F) :
    mirrorSquare ν 0 F ≤ ∫ σ, F σ ^ 2 ∂ν.toMeasure := by
  have hG := Stress.Fixed.Shell.flip_bounded hF 0 0
  have h₁ := (hF.mul hF).integrable ν
  have h₂ := (hG.mul hG).integrable ν
  have h := integral_mono (((hF.mul hG).integrable ν).const_mul 2) (h₁.add h₂) fun σ => by
    change 2 * (F σ * F _) ≤ F σ * F σ + F _ * F _
    nlinarith [sq_nonneg (F σ - F (σ ∘ axisReflection 0 0))]
  have hf : (∫ σ, (F * F) (σ ∘ axisReflection 0 0) ∂ν.toMeasure) = ∫ σ, (F * F) σ ∂ν.toMeasure :=
    Stress.Fixed.Shell.integral_flip hν 0 0 (hF.mul hF).1
  rw [integral_const_mul, integral_add' h₁ h₂] at h
  have h₃ : (∫ σ, F σ ^ 2 ∂ν.toMeasure) = ∫ σ, (F * F) σ ∂ν.toMeasure :=
    integral_congr_ae (.of_forall fun σ => sq (F σ))
  rw [h₃]
  change (∫ σ, F σ * F (σ ∘ axisReflection 0 0) ∂ν.toMeasure) ≤ _
  change 2 * (∫ σ, F σ * F (σ ∘ axisReflection 0 0) ∂ν.toMeasure) ≤
    (∫ σ, (F * F) σ ∂ν.toMeasure) + ∫ σ, (F * F) (σ ∘ axisReflection 0 0) ∂ν.toMeasure at h
  linarith

/-- Reflection Cauchy inequality with the ordinary second moment above. -/
theorem pairing_small (hν : IsFreeBoundaryState betaChi ν) (hX : Below 0 X)
    (hF : IsBoundedObservable F)
    (hf : ∃ A : Set Site, A.Finite ∧ A ⊆ {x | 0 ≤ 2 * x 0} ∧ DependsOn F A)
    (he : 0 ≤ e) (hs : mirrorSquare ν 0 X ≤ e ^ 2)
    (hB : (∫ σ, F σ ^ 2 ∂ν.toMeasure) ≤ B) :
    |∫ σ, X σ * F σ ∂ν.toMeasure| ≤ e * Real.sqrt B := by
  have h := hX.cauchy hν hF hf hs
  have hB₀ : 0 ≤ B := (integral_nonneg fun _ => sq_nonneg _).trans hB
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt hB₀]
  exact h.trans (mul_le_mul_of_nonneg_left ((square_le hν hF).trans hB) (sq_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify
end
