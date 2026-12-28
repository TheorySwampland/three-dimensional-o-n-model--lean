module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Jet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Dilate

/-! # Uniform first and second ordered motion estimates -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain.Variation

open Critical Critical.Interaction NonGaussian MeasureTheory Filter
open StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped Topology


open QFTInfra.Foundation


open Matrix Response.Root

variable {W : Grid.Window} {g : SpinGroup 3} {k R S d M : ℝ} {x y : Point 2}
    {X Y : Motion}

def SpeedBound (x : Point 2) (X : Motion) (R : ℝ) : Prop :=
  ‖velocity X x‖ ≤ R ∧ ‖X.2‖ ≤ R

theorem SpeedBound.nonneg (h : SpeedBound x X R) : 0 ≤ R :=
  (norm_nonneg _).trans h.2

theorem speed_bound (hk : 0 ≤ k) (hX : SpeedBound x X R) (hy : ‖y‖ ≤ 1) :
    ‖speed k x X y‖ ≤ (k + 2) * R := by
  rw [speed_eq, norm_neg, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_of_nonneg hk]
    exact mul_le_mul_of_nonneg_left hX.1 hk
  · refine (cross_bound y X.2).trans ?_
    exact mul_le_mul (mul_le_of_le_one_right (by norm_num) hy) hX.2
      (norm_nonneg _) (by norm_num)

theorem orient_speed_bound (hk : 0 ≤ k) (hX : SpeedBound x X R) (hy : ‖y‖ ≤ 1) (g : SpinGroup 3) :
    ‖orient g (speed k x X y)‖ ≤ 2 * ((k + 2) * R) :=
  (Grid.turn_le _ _).trans (mul_le_mul_of_nonneg_left (speed_bound hk hX hy) (by norm_num))

theorem orient_cross_bound (g : SpinGroup 3) {v w : Point 2}
    (hv : ‖v‖ ≤ R) (hw : ‖w‖ ≤ S) : ‖orient g (-(v ⨯₃ w))‖ ≤ 2 * (2 * R * S) := by
  have hR := (norm_nonneg _).trans hv
  refine (Grid.turn_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [norm_neg]
  exact (cross_bound v w).trans (mul_le_mul (mul_le_mul_of_nonneg_left hv
    (by norm_num)) hw (norm_nonneg _) (by positivity))

def firstPrice (W : Grid.Window) (k : ℝ) := derivativeBound W * (2 * (k + 2))

def secondPrice (W : Grid.Window) (k : ℝ) :=
  derivativeBound W * ((2 * (k + 2))^2 + 4 * (k + 2))

theorem firstPrice_pos (W : Grid.Window) (hk : 0 ≤ k) : 0 < firstPrice W k :=
  mul_pos (derivativeBound_pos _) (by positivity)

theorem secondPrice_pos (W : Grid.Window) (hk : 0 ≤ k) : 0 < secondPrice W k :=
  mul_pos (derivativeBound_pos _) (by positivity)

theorem apply_bound {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {L : E →L[ℝ] F} {v : E}
    (hL : ‖L‖ ≤ R) (hv : ‖v‖ ≤ S) : ‖L v‖ ≤ R * S :=
  (L.le_opNorm v).trans (mul_le_mul hL hv (norm_nonneg _) ((norm_nonneg _).trans hL))

theorem generator_bound (W : Grid.Window) (hk : 0 ≤ k) (g : SpinGroup 3)
    (hX : SpeedBound x X R) (y : Point 2) :
    |generator W k g x X y| ≤ firstPrice W k * R := by
  have h₀ := derivativeBound_pos W
  by_cases hy : generator W k g x X y = 0
  · rw [hy, abs_zero]
    exact mul_nonneg (firstPrice_pos W hk).le hX.nonneg
  have he := (derivative_le W (generator_orient hy)).1
  have hv := orient_speed_bound hk hX (generator_support hy) g⁻¹
  rw [generator, ← Real.norm_eq_abs]
  refine ((ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul he hv (norm_nonneg _) h₀.le)).trans_eq ?_
  unfold firstPrice
  ring

theorem orderedProfile_bound (W : Grid.Window) (hk : 0 ≤ k) (g : SpinGroup 3)
    (hX : SpeedBound x X R) (hY : SpeedBound x Y S) (y : Point 2) :
    |orderedProfile W k g x X Y y| ≤ secondPrice W k * R * S := by
  have hR := hX.nonneg
  have hS := hY.nonneg
  by_cases hy : orderedProfile W k g x X Y y = 0
  · rw [hy, abs_zero]
    exact mul_nonneg (mul_nonneg (secondPrice_pos W hk).le hR) hS
  obtain ⟨h₁, h₂⟩ := derivative_le W (ordered_orient hy)
  have h := orderedProfile_support hy
  have hx := orient_speed_bound hk hX h g⁻¹
  have hz := orient_speed_bound hk hY h g⁻¹
  have hc := orient_cross_bound g⁻¹ (speed_bound hk hX h) hY.2
  rw [orderedProfile, ← Real.norm_eq_abs]
  refine ((norm_add_le _ _).trans (add_le_add (apply_bound (apply_bound h₂ hx) hz)
    (apply_bound h₁ hc))).trans_eq ?_
  unfold secondPrice
  ring

theorem scaled_speedBound (hd : |d| ≤ 2) (hM : 1 ≤ M) (hx : ‖x‖ ≤ 500 * M)
    (a : Label) :
    SpeedBound (d • x) (dilate d (probe a)) (2002 * M) := by
  have hv : ‖d • (probe a).1‖ ≤ 2 := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) (probe_bound a).1).trans hd
  have hh : ‖d • x‖ ≤ 2 * (500 * M) := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hd hx (norm_nonneg _) (by norm_num)
  refine ⟨?_, (probe_bound a).2.trans (by linarith)⟩
  change ‖d • (probe a).1 + (d • x) ⨯₃ (probe a).2‖ ≤ _
  refine (norm_add_le _ _).trans ((add_le_add hv ((cross_bound _ _).trans
    (mul_le_of_le_one_right (by positivity) (probe_bound a).2))).trans ?_)
  linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain.Variation
end
