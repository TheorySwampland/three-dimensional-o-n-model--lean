module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Actual.Mean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The effective elimination on the lattice as a removal for the actual
symmetric class, in coordinates and linear in the coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin

open Filter Finset MeasureTheory
open Critical Stress.Fixed Stress.Fixed.Construction
open NonGaussian (betaChi)
open Selection.Network
open Uniqueness.Rank.Radial.Wall.Read (space)
open Eliminate (low)
open Eliminate.Wall (Test Outer row channel column erase erase_apply column_apply)
open Thermal.Exclusion.Wall.Prediction (Pin)
open scoped Classical Ring RealInnerProductSpace

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {Q : FieldLaw 2} {Δ q : ℝ} [FiniteDimensional ℝ (low Q Δ q)]
    {κ : Type} [Fintype κ] (e : OrthonormalBasis κ ℝ (low Q Δ q)) {i : ℕ}

omit [FiniteDimensional ℝ (low Q Δ q)] in
theorem template_even (hi : 1 ≤ i) (F : κ → Test i) (x : low Q Δ q) : template e turn ν F x ∈ Even ν := by
  refine center_even (continuous_gibbsAverage (column e F x).property.1
    ((column e F x).property.2.mono (Finset.coe_subset.mpr (Cut.box_subset (by omega)))))

omit [FiniteDimensional ℝ (low Q Δ q)] in
theorem template_add (F : κ → Test i) (x y : low Q Δ q) :
    template e turn ν F (x+y) = fun σ => template e turn ν F x σ+template e turn ν F y σ := by
  have hb (x : low Q Δ q) := (column e F x).property.1
  have hw (x : low Q Δ q) : IsBoundedObservable (fromWall (2*i) (column e F x).val) :=
    (hb x).gibbsAverage (box (2*i-1))
  have h₁ : fromWall (2*i) (column e F (x+y)).val =
      fun σ => fromWall (2*i) (column e F x).val σ+fromWall (2*i) (column e F y).val σ := by
    funext σ
    rw [map_add]
    exact integral_add ((hb x).integrable _) ((hb y).integrable _)
  have h₂ : mean turn (fromWall (2*i) (column e F (x+y)).val) = fun σ =>
      mean turn (fromWall (2*i) (column e F x).val) σ+mean turn (fromWall (2*i) (column e F y).val) σ := by
    rw [h₁]
    funext σ
    simp only [mean,sum_add_distrib,mul_add]
  unfold template
  rw [h₂]
  funext σ
  simp only [center]
  rw [integral_add ((turnMean_bounded (hw x)).integrable _) ((turnMean_bounded (hw y)).integrable _)]
  ring

omit [FiniteDimensional ℝ (low Q Δ q)] in
theorem template_smul (F : κ → Test i) (a : ℝ) (x : low Q Δ q) :
    template e turn ν F (a • x) = fun σ => a*template e turn ν F x σ := by
  have h₁ : fromWall (2*i) (column e F (a • x)).val = fun σ => a*fromWall (2*i) (column e F x).val σ := by
    funext σ
    rw [map_smul]
    exact integral_const_mul a _
  have h₂ : mean turn (fromWall (2*i) (column e F (a • x)).val) =
      fun σ => a*mean turn (fromWall (2*i) (column e F x).val) σ := by
    rw [h₁]
    funext σ
    simp only [mean,← mul_sum]
    ring
  unfold template
  rw [h₂]
  funext σ
  simp only [center]
  rw [integral_const_mul]
  ring

theorem even_removal {H : ℝ} (hH : 0 < H) (hp : Pin H) (hν : IsFreeBoundaryState betaChi ν)
    (hi : 1 ≤ i) {A C b B₀ : ℝ} {B : ℕ} (hB : 2 ≤ B) (hC : 0 ≤ C) (hB₀ : 0 ≤ B₀)
    {F : κ → Test i} {G : κ → Outer} (hF : ∀ j σ, |(F j).val σ| ≤ B₀)
    (h : Height.Effective e ν A C b B i F G) :
    Removal (Even ν) i (B*i) (2*(Fintype.card κ*B₀)+2*(2*C+1)) ((1+H)*(B:ℝ)^(-b))
      (template e turn ν F) (coefficient e ν F G) := by
  have hcol (x : low Q Δ q) := (column e F x).property
  have hwall (x : low Q Δ q) : IsBoundedObservable (fromWall (2*i) (column e F x).val) :=
    (hcol x).1.gibbsAverage _
  have hBi : 1 ≤ B*i := Nat.mul_pos (by omega) hi
  have hwalls (x : low Q Δ q) : DependsOn (fromWall (2*i) (column e F x).val) (box (B*i) : Set Site) :=
    wall_support (hcol x).1.1 ((hcol x).2.mono (Finset.coe_subset.mpr (Cut.box_subset
      (Nat.le_mul_of_pos_left i (by omega))))) (by omega) (Nat.mul_le_mul_right i hB)
  have hsize (x : low Q Δ q) (σ : Ω) : |template e turn ν F x σ| ≤ 2*(Fintype.card κ*B₀)*‖x‖ := by
    have h₁ (τ : Ω) : |fromWall (2*i) (column e F x).val τ| ≤ Fintype.card κ*B₀*‖x‖ := by
      refine abs_integral_le_integral_abs.trans ?_
      refine (integral_mono_of_nonneg (.of_forall fun τ => abs_nonneg _)
        (integrable_const (Fintype.card κ*B₀*‖x‖)) (.of_forall (column_bound e hF x))).trans_eq ?_
      rw [integral_const,probReal_univ,one_smul]
    exact (center_bound (mean_bound h₁) σ).trans_eq (by ring)
  refine ⟨fun x => (template_even e hi F x).2.measurable,fun x σ => ?_,fun x => ?_,
    fun X hX hb hs => ?_,fun X hX hb hs => ?_⟩
  · refine (hsize x σ).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    linarith only [hC]
  · exact fun σ τ hστ => congrArg (· - _) (turnMean_support (hwalls x) hστ)
  · rw [coefficient,dite_eq_left ⟨hb,hs⟩]
    have h₁ := h.row_le ⟨X,hb,hs⟩
    have h₂ := ((channel e ν F G)⁻¹ʳ).le_of_opNorm_le_of_le h.inverse h₁
    have h₃ := Stress.Fixed.prediction_nonneg X i
    refine h₂.trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ h₃
    have : 0 ≤ 2*(Fintype.card κ*B₀) := by positivity
    linarith only [this]
  · let Y : Test i := ⟨X,hb,hs⟩
    let x := (channel e ν F G)⁻¹ʳ (row e ν i G Y)
    let Z : Ω → ℝ := fun σ => X σ-fromWall (2*i) (column e F x).val σ
    have hZ : IsBoundedObservable Z := hb.sub (hwall x)
    have hx : coefficient e ν F G X = x := dite_eq_left ⟨hb,hs⟩
    have hZs : DependsOn Z (box (B*i) : Set Site) := fun σ τ hστ =>
      congrArg₂ (· - ·) (hs.mono (Finset.coe_subset.mpr (Cut.box_subset
        (Nat.le_mul_of_pos_left i (by omega)))) hστ) (hwalls x hστ)
    have he : (fun σ => X σ-template e turn ν F (coefficient e ν F G X) σ) = center ν (mean turn Z) := by
      rw [hx]
      unfold Z
      rw [mean_sub,center_sub (turnMean_bounded hb) (turnMean_bounded (hwall x)),center_fixed hX.1]
      rfl
    have hpred : prediction Z (B*i) = prediction (erase e ν F G Y).val (B*i) := by
      have h₁ : (erase e ν F G Y).val = fun σ => X σ-(column e F x).val σ := by
        rw [erase_apply]
        rfl
      have h₃ : IsBoundedObservable fun σ => X σ-(column e F x).val σ := hb.sub (hcol x).1
      rw [h₁,prediction_eq_gibbsAverage hZ.1,prediction_eq_gibbsAverage h₃.1]
      refine integral_congr_ae (.of_forall fun σ => congrArg abs ?_)
      have h₂ := congrFun (gibbsAverage_tower (show box (2*i-1) ⊆ box (B*i-1) from
        Cut.box_subset (Nat.sub_le_sub_right (Nat.mul_le_mul_right i hB) 1)) (hcol x).1) σ
      change ∫ τ, (X τ-fromWall (2*i) (column e F x).val τ) ∂_ = ∫ τ, (X τ-(column e F x).val τ) ∂_
      rw [integral_sub (hb.integrable _) ((hwall x).integrable _),
        integral_sub (hb.integrable _) ((hcol x).1.integrable _)]
      exact congrArg (_ - ·) h₂
    rw [he]
    refine (center_prediction hH hp hν hZ hZs hBi).trans ?_
    rw [hpred,mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.step Y) (by positivity)

/-- A removal in the coordinates of an orthonormal basis. -/
theorem Removal.coordinates {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (f : OrthonormalBasis κ ℝ F) {𝒳 : Set (Ω → ℝ)} {u v : ℕ} {C η : ℝ} {l : F → Ω → ℝ}
    {c : (Ω → ℝ) → F} (hC : 0 ≤ C) (h : Removal 𝒳 u v C η l c) :
    Removal 𝒳 u v ((Fintype.card κ+1)*C) η (fun a : κ → ℝ => l (∑ x, a x • f x))
      (fun X x => ⟪f x,c X⟫) where
  measurable a := h.measurable _
  size a σ := by
    refine (h.size _ σ).trans ?_
    have h₁ : ‖∑ x, a x • f x‖ ≤ Fintype.card κ*‖a‖ := by
      refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ ‖a‖ fun x _ => ?_).trans_eq (by
        rw [card_univ,nsmul_eq_mul]))
      rw [norm_smul,f.orthonormal.1,mul_one]
      exact norm_le_pi_norm a x
    have h₂ := mul_le_mul_of_nonneg_left h₁ hC
    have h₃ := mul_nonneg hC (norm_nonneg a)
    linarith only [h₂,h₃]
  support a := h.support _
  coef_le X hX hb hs := by
    have h₁ := h.coef_le X hX hb hs
    have h₂ : ‖fun x => ⟪f x,c X⟫‖ ≤ ‖c X‖ := by
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun x => ?_
      have h₃ := norm_inner_le_norm (𝕜 := ℝ) (f x) (c X)
      rwa [f.orthonormal.1,one_mul] at h₃
    refine (h₂.trans h₁).trans ?_
    have h₃ : 0 ≤ Fintype.card κ*(C*prediction X u) :=
      mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hC (Stress.Fixed.prediction_nonneg X u))
    linarith only [h₃]
  rest X hX hb hs := by
    have h₁ := h.rest X hX hb hs
    rwa [← f.sum_repr' (c X)] at h₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin
end
