module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Level
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Midpoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Gap
import Mathlib.Tactic.Linarith

/-! Determine the physical state from the readings on the same time
plane. Only after radial propagation has selected energy four do we
apply the operator giving the reflected norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial

open Real Threshold
open Threshold.Transport.Cut (Heat)
open scoped RealInnerProductSpace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {S : ℝ → E →L[ℝ] E} {J : E →ₗ[ℝ] F} {y : ℝ → F} {x : ℝ → E}
    {η : ℝ}

/-- One vector at each starting radius. All larger mirror heights use
this vector and the same injective map after removing the dilation. -/
def Board (S : ℝ → E →L[ℝ] E) (J : E →ₗ[ℝ] F) (y : ℝ → F) (η : ℝ) : Prop :=
  ∃ A : ℝ, ∀ r : ℝ, ∃ v : E, ‖v‖ ≤ A * exp (-(4*r) + η*|r|) ∧
    ∀ t ≥ r, y t = J (S (t-r) v)

theorem Board.read (h : Board S J y η) (hJ : Function.Injective J)
    (h₀ : ∀ v, S 0 v = v) :
    ∃ x : ℝ → E, (∀ t, y t = J (x t)) ∧
      (∀ t u, 0 ≤ u → x (t+u) = S u (x t)) ∧
      ∃ A : ℝ, ∀ t, ‖x t‖ ≤ A * exp (-(4*t) + η*|t|) := by
  obtain ⟨A,hA⟩ := h
  choose x hx hy using hA
  have ht (t : ℝ) : y t = J (x t) := by simpa only [sub_self,h₀] using hy t t le_rfl
  refine ⟨x,ht,fun t u hu => hJ ?_,A,hx⟩
  rw [← ht,hy t (t+u) (le_add_of_nonneg_right hu),add_sub_cancel_left]

private theorem radial_inner (hs : ∀ u ≥ 0, (S u).toLinearMap.IsSymmetric)
    (hp : ∀ t u, 0 ≤ u → x (t+u) = S u (x t)) (a b : ℝ) (hab : a ≤ b) :
    ⟪x a,x b⟫ = ‖x ((a+b)/2)‖^2 := by
  let r := (b-a)/2
  have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr hab) two_pos.le
  have he : ⟪S r (x a),x (a+r)⟫ = ⟪x a,S r (x (a+r))⟫ := hs r hr _ _
  rw [← hp _ _ hr,← hp _ _ hr,real_inner_self_eq_norm_sq,
    show a+r+r=b by unfold r; ring,show a+r=(a+b)/2 by unfold r; ring] at he
  exact he.symm

theorem Board.scale (h : Board S J y η) (hJ : Function.Injective J)
    (h₀ : ∀ v, S 0 v = v) (hT : Heat (S 1))
    (hs : ∀ u ≥ 0, (S u).toLinearMap.IsSymmetric)
    (hh : ∀ v, S 1 v = S (1/2) (S (1/2) v))
    (hη : 0 ≤ η) (hg : ∀ d, |4-d| ≤ η → ∀ v ∈ level (S 1) d, v ≠ 0 → d = 4)
    (z : ℝ) : y z = exp (-(4*z)) • y 0 := by
  obtain ⟨x,he,hu,A,hA⟩ := h.read hJ h₀
  have hp (v : E) : 0 ≤ ⟪S 1 v,v⟫ := by
    have hsym : ⟪S (1/2) (S (1/2) v),v⟫ = ⟪S (1/2) v,S (1/2) v⟫ :=
      hs _ (half_pos one_pos).le _ _
    rw [hh,hsym,real_inner_self_eq_norm_sq]
    exact sq_nonneg _
  have hmid (a b : ℝ) : ⟪x a,x b⟫ = ‖x ((a+b)/2)‖^2 := by
    rcases le_total a b with hab | hba
    · exact radial_inner hs hu a b hab
    rw [real_inner_comm,add_comm a b]
    exact radial_inner hs hu b a hba
  have hper := eigen hT hp hη (fun u => hu u 1 zero_le_one) hA hg
  rw [he,homogeneous hper hmid hη ⟨A,hA⟩ z,map_smul,he]

/-- Choose the rate before seeing the peaks. Only a finite band in
the space of this one physical system enters the choice. -/
theorem scales [FiniteDimensional ℝ (band (S 1) 5)]
    (hJ : Function.Injective J) (h₀ : ∀ v, S 0 v = v) (hT : Heat (S 1))
    (hs : ∀ u ≥ 0, (S u).toLinearMap.IsSymmetric)
    (hh : ∀ v, S 1 v = S (1/2) (S (1/2) v)) :
    ∃ δ ∈ Set.Ioc (0:ℝ) 1, ∀ η ∈ Set.Ioc (0:ℝ) δ, ∀ y : ℝ → F, Board S J y η →
      ∀ z, ‖y z‖ = exp (-(4*z)) * ‖y 0‖ := by
  obtain ⟨δ,hδ,hg⟩ := gap (S 1)
  refine ⟨δ,hδ,fun η hη y h z => ?_⟩
  rw [h.scale hJ h₀ hT hs hh hη.1.le (fun d hd => hg d (hd.trans hη.2)) z,
    norm_smul_of_nonneg (exp_pos _).le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial
end
