module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Model
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Angle.Mono
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Twist.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Sign.Place

/-! # Comparison of the weakened coefficients on the mixed graph -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band.Sign

open Critical.AxialComparison Construction Construction.WallGate
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin
open StatisticalMechanics StatisticalMechanics.PhaseDiagram Filter MeasureTheory NonGaussian
open scoped Topology unitInterval

open XY.Current (internalBonds)
open NonGaussian.Threshold (betaChi_pos)

variable {Ω S T : Finset Site} {δ : ℝ} {p : ↥Ω → ℝ}

/-- The first color saturates at both ends. Interior attenuation
is held fixed, the same at the two colors. -/
def length (D : Finset Site) (p : ↥Ω → ℝ) (x : ↥Ω) : ℝ :=
  if x.val ∈ D then 1 else p x

def enlarged (S T : Finset Site) (p : ↥Ω → ℝ) (e : ↥(internalBonds Ω)) : ℝ :=
  betaChi * length (S ∪ T) p (Angle.start Ω e) * length (S ∪ T) p (Angle.stop Ω e)

theorem length_mem (hp : ∀ x, p x ∈ Set.Icc (0 : ℝ) 1) (D : Finset Site) (x : ↥Ω) :
    length D p x ∈ Set.Icc (0 : ℝ) 1 := by
  unfold length
  split
  · exact ⟨zero_le_one, le_rfl⟩
  · exact hp x

theorem enlarged_nonneg (hp : ∀ x, p x ∈ Set.Icc (0 : ℝ) 1) (S T : Finset Site) :
    0 ≤ enlarged S T p := fun e =>
  mul_nonneg (mul_nonneg betaChi_pos.le (length_mem hp _ (Angle.start Ω e)).1)
    (length_mem hp _ (Angle.stop Ω e)).1

theorem enlarged_le (hp : ∀ x, p x ∈ Set.Icc (0 : ℝ) 1) (S T : Finset Site) :
    enlarged S T p ≤ fun _ => betaChi := by
  intro e
  exact (mul_le_of_le_one_right (mul_nonneg betaChi_pos.le (length_mem hp _ _).1)
    (length_mem hp _ _).2).trans (mul_le_of_le_one_right betaChi_pos.le (length_mem hp _ _).2)

theorem enlarged_cross (hp : ∀ x, p x ∈ Set.Icc (0 : ℝ) 1)
    (hd : Disjoint S T) (hc : Angle.UniformCross Ω S T δ) (t : ℝ) (ht : 0 < t) :
    Angle.cross (Angle.start Ω) (Angle.stop Ω) (enlarged S T p)
      (Angle.pinField (region Ω S) t) (Angle.pinField (region Ω T) t) ≤ δ := by
  rw [Angle.pinField_region, Angle.pinField_region]
  have hn (D : Finset Site) : 0 ≤ Angle.supported Ω D t := fun _ => ite_nonneg ht.le le_rfl
  refine (Angle.cross_mono _ _ (enlarged_nonneg hp S T) (enlarged_le hp S T)
    (hn S) (hn T) le_rfl le_rfl ?_).trans (hc t ht)
  intro x
  by_cases hs : x.val ∈ S
  · simp [Angle.supported, Finset.disjoint_left.mp hd hs]
  · simp [Angle.supported, hs]

variable (M : Model Ω S T)

theorem coefficient_le (hp : ∀ x, p x ∈ Set.Icc (0 : ℝ) 1)
    (i : Fin 2) (x : ↥Ω) :
    M.coeff i x * p (M.owner i x) ≤ length (S ∪ T) p x := by
  by_cases h : x.val ∈ S ∪ T
  · rw [length, ite_eq_left h]
    exact (mul_le_of_le_one_right (M.bound i x).1 (hp _).2).trans (M.bound i x).2
  · rw [length, ite_eq_right h, M.unit i x h, M.inside i x h, one_mul]

theorem coupling_nonneg (hp : ∀ x, p x ∈ Set.Icc (0 : ℝ) 1)
    (i : Fin 2) : 0 ≤ M.coupling p i := by
  intro e
  have hb : 0 ≤ M.base i e := ite_nonneg le_rfl
    (mul_nonneg (mul_nonneg betaChi_pos.le (M.bound _ _).1) (M.bound _ _).1)
  exact mul_nonneg (mul_nonneg hb (hp _).1) (hp _).1

theorem coupling_le (hp : ∀ x, p x ∈ Set.Icc (0 : ℝ) 1)
    (i : Fin 2) : M.coupling p i ≤ enlarged S T p := by
  intro e
  let x := Angle.start Ω e
  let y := Angle.stop Ω e
  by_cases h : x.val ∈ S ∪ T ∧ y.val ∈ S ∪ T
  · rw [Model.coupling, show M.base i e = 0 from ite_eq_left h, zero_mul, zero_mul]
    exact enlarged_nonneg hp S T e
  have h₁ := coefficient_le M hp i x
  have h₂ := coefficient_le M hp i y
  rw [Model.coupling, show M.base i e = betaChi * M.coeff i x * M.coeff i y from
    ite_eq_right h]
  change _ * p (M.owner i x) * p (M.owner i y) ≤ _
  calc
    _ = betaChi * (M.coeff i x * p (M.owner i x)) * (M.coeff i y * p (M.owner i y)) := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left h₁ betaChi_pos.le) h₂
      (mul_nonneg (M.bound _ _).1 (hp _).1) (mul_nonneg betaChi_pos.le (length_mem hp _ _).1)

theorem noend {x : ↥Ω} (h : x ∉ region Ω S ∪ region Ω T) : x.val ∉ S ∪ T := by
  simpa using h

theorem erased_nonneg (hp : ∀ x, p x ∈ Set.Icc (0 : ℝ) 1)
    (S T : Finset Site) : 0 ≤ eraseEnds (region Ω S ∪ region Ω T)
      (Angle.start Ω) (Angle.stop Ω) (enlarged S T p) :=
  fun e => ite_nonneg le_rfl (enlarged_nonneg hp S T e)

theorem erased_le (hp : ∀ x, p x ∈ Set.Icc (0 : ℝ) 1) (i : Fin 2) :
    eraseEnds (region Ω S ∪ region Ω T) (Angle.start Ω) (Angle.stop Ω)
      (enlarged S T p) ≤ M.coupling p i := by
  intro e
  unfold eraseEnds
  split
  · exact coupling_nonneg M hp i e
  · rename_i h
    have h₁ := noend (not_or.mp h).1
    have h₂ := noend (not_or.mp h).2
    have hz : ¬ ((Angle.start Ω e).val ∈ S ∪ T ∧ (Angle.stop Ω e).val ∈ S ∪ T) :=
      fun hx => h₁ hx.1
    simp only [Model.coupling, Model.base, ite_eq_right hz, M.unit i _ h₁, M.unit i _ h₂,
      Model.start, Model.stop, M.inside i _ h₁, M.inside i _ h₂, enlarged, length,
      ite_eq_right h₁, ite_eq_right h₂, mul_one, le_refl]

theorem collapse_owner (hd : Disjoint S T) (a b : ↥Ω) (i : Fin 2) (x : ↥Ω) :
    collapse (region Ω S) (region Ω T) a b (M.owner i x) =
      collapse (region Ω S) (region Ω T) a b x := by
  by_cases hs : x.val ∈ S
  · simp [collapse, hs, M.left i x hs]
  by_cases ht : x.val ∈ T
  · have hx := M.right i x ht
    simp [collapse, hx, hs, ht, Finset.disjoint_left.mp hd.symm hx]
  exact congrArg _ (M.inside i x (by simp [hs, ht]))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band.Sign
end
