module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude.Direction
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude.Signs
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Projection

/-! Use the actual squared coordinate as the observation. For fixed
projection, this is a monotone continuous rescaling of the squared
planar amplitude including at radius zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin
open AxialComparison
open scoped unitInterval

open Charge (Disc discRadius discRadius_nonneg continuous_discRadius spinProj joinSpin)
open Activation (Record pr continuous_pr)
open Sign (Assignment height)
open scoped InnerProductSpace

variable {N : ℕ+} {i j : Fin N} {D Λ : Finset Site} {β : ℝ}

def axis (i : Fin N) : Spin N :=
  ⟨EuclideanSpace.single i 1,by simp [EuclideanSpace.single,PiLp.norm_single]⟩

theorem height_axis (i : Fin N) (s : Spin N) : height (axis i) s = s.val i := by
  simp [height,axis,EuclideanSpace.inner_single_left]

theorem axis_orthogonal (h : i ≠ j) : ⟪(axis i).val,(axis j).val⟫_ℝ = 0 := by
  change height (axis i) (axis j) = 0
  rw [height_axis]
  simp [axis,EuclideanSpace.single,h]

def coordinate (i : Fin N) (τ : SpinConfiguration N) (x : Site) : ℝ := (τ x).val i

theorem continuous_coordinate (i : Fin N) : Continuous (coordinate i) :=
  continuous_pi fun x =>
    (EuclideanSpace.proj i).continuous.comp (continuous_subtypeVal.comp (continuous_apply x))

theorem abs_coordinate (i : Fin N) (τ : SpinConfiguration N) (x : Site) :
    |coordinate i τ x| ≤ 1 := by
  rw [← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le (τ x).val i).trans_eq (norm_eq_of_mem_sphere (τ x))

def length (U : Record i j) : Site → ℝ := fun x => discRadius (U x)

theorem length_nonneg (U : Record i j) : 0 ≤ length U := fun _ => discRadius_nonneg _

theorem length_le (U : Record i j) (x : Site) : length U x ≤ 1 :=
  Real.sqrt_le_one.mpr (sub_le_self _ (sq_nonneg _))

theorem continuous_length (i j : Fin N) : Continuous (length (i := i) (j := j)) :=
  continuous_pi fun x => (continuous_discRadius i j).comp (continuous_apply x)

def square (i : Fin N) (τ : SpinConfiguration N) (x : Site) : I :=
  ⟨coordinate i τ x ^ 2,sq_nonneg _,by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (abs_coordinate i τ x)⟩

theorem continuous_square (i : Fin N) : Continuous (square i) :=
  continuous_pi fun x => (((continuous_apply x).comp (continuous_coordinate i)).pow 2).subtype_mk _

theorem sum_square (h : i ≠ j) (τ : SpinConfiguration N) (x : Site) :
    (square i τ x).val + (square j τ x).val = length (pr i j τ) x ^ 2 := by
  rw [length,Charge.discRadius_sq,pr,← Charge.norm_coord_sq h,Complex.sq_norm,Complex.normSq_apply]
  simp [square,coordinate,Charge.coord,sq]

def scaled (U : Record i j) (t : ↥D → I) (x : ↥D) : I :=
  ⟨length U x.val ^ 2 * (t x).val,mul_nonneg (sq_nonneg _) (t x).property.1,
    (mul_le_of_le_one_right (sq_nonneg _) (t x).property.2).trans
      (pow_le_one₀ (length_nonneg U _) (length_le U _))⟩

theorem scaled_mono (U : Record i j) : Monotone (scaled (D := D) U) :=
  fun _ _ h x => mul_le_mul_of_nonneg_left (h x) (sq_nonneg _)

theorem continuous_scaled (i j : Fin N) (D : Finset Site) :
    Continuous (Function.uncurry (scaled (i := i) (j := j) (D := D))) :=
  continuous_pi fun x =>
    ((((continuous_apply x.val).comp ((continuous_length i j).comp continuous_fst)).pow 2).mul
      (continuous_subtypeVal.comp ((continuous_apply x).comp continuous_snd))).subtype_mk _

theorem scaled_read (h : D ⊆ Λ) (U : Record i j) (t : ↥Λ → I) :
    read h (scaled U t) = scaled U (read h t) := rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude
end
