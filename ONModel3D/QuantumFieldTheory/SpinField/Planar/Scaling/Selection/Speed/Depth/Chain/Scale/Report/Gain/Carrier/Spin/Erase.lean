module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Symmetric
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Height.Visit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Limit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An effective elimination on the lattice gives a removal for the
symmetric centered functions. The templates are averaged from a wall,
over the group, and centered; they are continuous afterwards. -/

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
open scoped Classical Ring RealInnerProductSpace Topology

local notation "Ω" => SpinConfiguration 2

/-- A local reading in infinite volume is dominated by the free cube. -/
theorem volume_bound {H : ℝ} (hH : 0 < H) (hp : Pin H) {ν : ProbabilityMeasure Ω}
    (hν : IsFreeBoundaryState betaChi ν) {r : ℕ} (hr : 1 ≤ r) {X : Ω → ℝ}
    (hX : IsBoundedObservable X) (hs : DependsOn X (box r : Set Site)) :
    ∫ σ, |X σ| ∂ν.toMeasure ≤ H*∫ σ, |X σ| ∂(freeCube r).toMeasure := by
  let Y : Ω → ℝ := fun σ => |X σ|
  have hY : IsBoundedObservable Y := by
    obtain ⟨B,hB⟩ := hX.2
    exact ⟨hX.1.abs,B,fun σ => by rw [abs_abs]; exact hB σ⟩
  have hG : IsBoundedObservable (fromWall r Y) := hY.gibbsAverage _
  have h₀ (σ : Ω) : 0 ≤ fromWall r Y σ := integral_nonneg fun τ => abs_nonneg _
  have h₁ : ∫ σ, Y σ ∂ν.toMeasure = ∫ σ, fromWall r Y σ ∂ν.toMeasure :=
    StatisticalMechanics.integral_update_of_gibbs (StatisticalMechanics.free_isGibbs hν) (box (r-1)) (hY.integrable ν)
  have h₂ : ∫ σ, Y σ ∂(freeCube r).toMeasure = ∫ σ, fromWall r Y σ ∂(freeCube r).toMeasure :=
    (free_average hr le_rfl hY).symm
  have hd : DependsOn (fromWall r Y) (cubeWall r : Set Site) :=
    wall_dependsOn hr hY.1 fun σ τ e => congrArg abs (hs e)
  have hz : Apart (fun _ : Fin 1 => (0:Site)) r := fun _ _ h => (h (Subsingleton.elim _ _)).elim
  have h := WallGate.wall_bound hν hH hr (hp r hr) hz (fun _ => fromWall r Y) (fun _ => hG)
    fun _ => hd
  simp only [boxWord,Fintype.prod_unique,pow_one] at h
  have hshift (σ : Ω) : QFTInfra.Lattice.MaximalCorrelation.translate (0:Site) σ = σ := by
    funext x
    simp [QFTInfra.Lattice.MaximalCorrelation.translate]
  simp only [hshift,abs_of_nonneg (h₀ _)] at h
  change ∫ σ, Y σ ∂ν.toMeasure ≤ H*∫ σ, Y σ ∂(freeCube r).toMeasure
  rw [h₁,h₂]
  exact h

variable {Γ : Type} [Group Γ] [Fintype Γ] {T : Γ → Ω → Ω} {ν : ProbabilityMeasure Ω}
    {Q : FieldLaw 2} {Δ q : ℝ} [FiniteDimensional ℝ (low Q Δ q)] {κ : Type} [Fintype κ]
    (e : OrthonormalBasis κ ℝ (low Q Δ q)) {i : ℕ}

/-- The symmetric centered template of one low vector. -/
def template (T : Γ → Ω → Ω) (ν : ProbabilityMeasure Ω) (F : κ → Test i) (x : low Q Δ q) : Ω → ℝ :=
  center ν (mean T (fromWall (2*i) (column e F x).val))

/-- The coefficient of the low vector in a reading. -/
def coefficient (ν : ProbabilityMeasure Ω) (F : κ → Test i) (G : κ → Outer) (X : Ω → ℝ) :
    low Q Δ q :=
  if h : IsBoundedObservable X ∧ DependsOn X (box i : Set Site) then
    (channel e ν F G)⁻¹ʳ (row e ν i G ⟨X,h⟩) else 0

omit [FiniteDimensional ℝ (low Q Δ q)] in
theorem column_bound {F : κ → Test i} {B : ℝ} (hF : ∀ j σ, |(F j).val σ| ≤ B) (x : low Q Δ q)
    (σ : Ω) : |(column e F x).val σ| ≤ Fintype.card κ*B*‖x‖ := by
  rw [column_apply,Submodule.coe_sum,Finset.sum_apply]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (B*‖x‖) fun j _ => ?_).trans_eq ?_)
  · rw [Submodule.coe_smul_of_tower,Pi.smul_apply,smul_eq_mul,abs_mul,mul_comm]
    have h := abs_real_inner_le_norm (e j) x
    rw [e.orthonormal.1,one_mul] at h
    exact mul_le_mul (hF j σ) h (abs_nonneg _) ((abs_nonneg _).trans (hF j σ))
  · rw [card_univ,nsmul_eq_mul,mul_assoc]

theorem removal {H : ℝ} (hH : 0 < H) (hp : Pin H) (hν : IsFreeBoundaryState betaChi ν)
    (ha : Acts T ν) (hi : 1 ≤ i) {A C b B₀ : ℝ} {B : ℕ} (hB : 2 ≤ B) (hC : 0 ≤ C) (hB₀ : 0 ≤ B₀)
    {F : κ → Test i} {G : κ → Outer} (hF : ∀ j σ, |(F j).val σ| ≤ B₀)
    (h : Height.Effective e ν A C b B i F G) :
    Removal (Balanced T ν) i (B*i) (2*(Fintype.card κ*B₀)+2*(2*C+1)) ((1+H)*(B:ℝ)^(-b))
      (template e T ν F) (coefficient e ν F G) := by
  have hcol (x : low Q Δ q) := (column e F x).property
  have hwall (x : low Q Δ q) : IsBoundedObservable (fromWall (2*i) (column e F x).val) :=
    (hcol x).1.gibbsAverage _
  have hsize (x : low Q Δ q) (σ : Ω) : |template e T ν F x σ| ≤ 2*(Fintype.card κ*B₀)*‖x‖ := by
    have h₁ (τ : Ω) : |fromWall (2*i) (column e F x).val τ| ≤ Fintype.card κ*B₀*‖x‖ := by
      refine abs_integral_le_integral_abs.trans ?_
      refine (integral_mono_of_nonneg (.of_forall fun τ => abs_nonneg _)
        (integrable_const (Fintype.card κ*B₀*‖x‖)) (.of_forall (column_bound e hF x))).trans_eq ?_
      rw [integral_const,probReal_univ,one_smul]
    exact (center_bound (mean_bound h₁) σ).trans_eq (by ring)
  refine ⟨fun x => (center_bounded (mean_bounded ha (hwall x))).1,fun x σ => ?_,fun x => ?_,
    fun X hX hb hs => ?_,fun X hX hb hs => ?_⟩
  · refine (hsize x σ).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    linarith only [hC]
  · have h₁ : DependsOn (fromWall (2*i) (column e F x).val) (box (B*i) : Set Site) :=
      wall_support (hcol x).1.1 ((hcol x).2.mono (Finset.coe_subset.mpr (Cut.box_subset
        (Nat.le_mul_of_pos_left i (by omega))))) (by omega) (Nat.mul_le_mul_right i hB)
    exact fun σ τ hστ => congrArg (· - _) (mean_support ha h₁ hστ)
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
    have hBi : 1 ≤ B*i := Nat.mul_pos (by omega) hi
    have hZs : DependsOn Z (box (B*i) : Set Site) := by
      have h₁ : DependsOn (fromWall (2*i) (column e F x).val) (box (B*i) : Set Site) :=
        wall_support (hcol x).1.1 ((hcol x).2.mono (Finset.coe_subset.mpr (Cut.box_subset
          (Nat.le_mul_of_pos_left i (by omega))))) (by omega) (Nat.mul_le_mul_right i hB)
      exact fun σ τ hστ => congrArg₂ (· - ·) (hs.mono (Finset.coe_subset.mpr (Cut.box_subset
        (Nat.le_mul_of_pos_left i (by omega)))) hστ) (h₁ hστ)
    have he : (fun σ => X σ-template e T ν F (coefficient e ν F G X) σ) = center ν (mean T Z) := by
      rw [hx]
      unfold Z
      rw [mean_sub,center_sub (mean_bounded ha hb) (mean_bounded ha (hwall x)),center_fixed hX]
      rfl
    have hm := mean_bounded ha hZ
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
    have hmean : |∫ σ, mean T Z σ ∂ν.toMeasure| ≤ H*prediction Z (B*i) := by
      rw [mean_integral ha hZ]
      have hG := hZ.gibbsAverage (box (B*i-1))
      have h₁ : ∫ σ, Z σ ∂ν.toMeasure = ∫ σ, fromWall (B*i) Z σ ∂ν.toMeasure :=
        StatisticalMechanics.integral_update_of_gibbs (StatisticalMechanics.free_isGibbs hν) (box (B*i-1)) (hZ.integrable ν)
      rw [h₁,prediction_eq_gibbsAverage hZ.1]
      exact abs_integral_le_integral_abs.trans (volume_bound hH hp hν hBi hG
        (wall_support hZ.1 hZs hBi le_rfl))
    have hcent : prediction (center ν (mean T Z)) (B*i) ≤ (1+H)*prediction Z (B*i) := by
      have h₁ := prediction_add_le hm (.of_continuous (continuous_const
        (y := -∫ τ, mean T Z τ ∂ν.toMeasure))) (B*i)
      have h₂ : prediction (fun _ : Ω => -∫ τ, mean T Z τ ∂ν.toMeasure) (B*i) ≤
          H*prediction Z (B*i) := by
        refine (prediction_le_integral hBi measurable_const (integrable_const _)).trans ?_
        rw [integral_const,probReal_univ,one_smul,abs_neg]
        exact hmean
      have h₃ := mean_prediction ha hZ (B*i)
      have h₄ : center ν (mean T Z) = mean T Z+fun _ : Ω => -∫ τ, mean T Z τ ∂ν.toMeasure :=
        funext fun σ => sub_eq_add_neg _ _
      rw [h₄]
      linarith only [h₁,h₂,h₃]
    rw [he]
    refine hcent.trans ?_
    rw [hpred,mul_assoc]
    exact mul_le_mul_of_nonneg_left (h.step Y) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin
end
