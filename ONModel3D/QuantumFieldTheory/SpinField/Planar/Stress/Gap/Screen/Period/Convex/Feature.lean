module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Period.Convex.Positive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Period.Convex.Geometry
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Double

/-! # The exponential dot kernel for the crossing bonds -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Period

open Filter MeasureTheory
open StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge

variable {B H : Type} {L : ℕ} [NeZero L]

namespace Convex

theorem real_comm (x y : Circle) : XY.re (x/y) = XY.re (y/x) := by
  rw [XY.real_div, XY.real_div]
  ring

theorem im_reverse (x y : Circle) : XY.im (x/y) = -XY.im (y/x) := by
  rw [show x/y = (y/x)⁻¹ by rw [inv_div],XY.im,Circle.coe_inv_eq_conj,Complex.conj_im]
  rfl

variable (s : ℕ) (u v : H → B)

def energy (u v : H → B) (e : Edge L B H) (σ : SpinTable L B) :=
  XY.re (σ (start u e) / σ (stop v e))

omit [NeZero L] in
theorem energy_flip (e : Edge L B H) (σ : SpinTable L B) :
    energy u v e (σ ∘ flip L s B) = energy u v (back s e) σ := by
  rcases e with ⟨t,z|h⟩
  · change XY.re (σ (rev s t,z)/σ (rev s (t+1),z)) =
      XY.re (σ (rev s (t+1),z)/σ (rev s (t+1)+1,z))
    rw [rev_step,sub_add_cancel, real_comm]
  rfl

variable [Fintype B]

theorem weight_flip [Fintype H] (β : ℝ) (σ : SpinTable L B) :
    weight L u v β (σ ∘ flip L s B) = weight L u v β σ := by
  change Real.exp (∑ e, β * energy u v e (σ ∘ flip L s B)) =
    Real.exp (∑ e, β * energy u v e σ)
  simp only [energy_flip]
  exact congrArg Real.exp (Equiv.sum_comp (edgeFlip L s B H) (fun e => β * energy u v e σ))

open scoped Classical

/-- Bonds on a fixed layer are shared equally. The crossing bonds will
instead be represented by the boundary features. -/
def part (β : ℝ) (e : Edge L B H) (σ : SpinTable L B) : ℝ :=
  if inside s u v e then
    (if inside s u v (back s e) then β/2 else β) * energy u v e σ
  else 0

def interior [Fintype H] (β : ℝ) (σ : SpinTable L B) : ℝ :=
  Real.exp (∑ e, part s u v β e σ)

def chosen (e : Edge L B H) : Vertex L B :=
  if start u e ∈ half L s B then start u e else stop v e

def feature (i : Edge L B H × Bool) (σ : SpinTable L B) : ℝ :=
  if inside s u v i.1 ∨ inside s u v (back s i.1) then 0 else
    if i.2 then XY.re (σ (chosen s u v i.1)) else XY.im (σ (chosen s u v i.1))

theorem part_test (β : ℝ) (e : Edge L B H) : Test (half L s B) (part s u v β e) := by
  unfold part
  by_cases h : inside s u v e
  · simp only [ite_eq_left h]
    have he : Continuous (energy u v e) := XY.continuous_re.comp
      ((continuous_apply (start u e)).div' (continuous_apply (stop v e)))
    refine ⟨continuous_const.mul he, ?_⟩
    intro σ τ hh
    simp only [energy, hh _ h.1, hh _ h.2]
  · simp only [ite_eq_right h]
    exact ⟨continuous_const,fun _ _ _ => rfl⟩

theorem interior_test [Fintype H] (β : ℝ) :
    Test (half L s B) (interior s u v β) := by
  refine ⟨(continuous_finsetSum _ (fun e _ => (part_test s u v β e).cont)).rexp, ?_⟩
  intro σ τ hh
  exact congrArg Real.exp (Finset.sum_congr rfl fun e _ => (part_test s u v β e).same _ _ hh)

theorem feature_test (hs : s ≤ 1) (i : Edge L B H × Bool) :
    Test (half L s B) (feature s u v i) := by
  unfold feature
  by_cases h : inside s u v i.1 ∨ inside s u v (back s i.1)
  · simp only [ite_eq_left h]
    exact ⟨continuous_const,fun _ _ _ => rfl⟩
  have hi : chosen s u v i.1 ∈ half L s B := by
    rw [chosen]
    split
    · assumption
    · have he := outside_edge hs u v i.1 (not_or.mp h).1 (not_or.mp h).2
      rw [← he]
      exact (either_half hs _).resolve_left (by assumption)
  refine ⟨?_, ?_⟩
  · simp only [ite_eq_right h]
    by_cases hb : i.2 = true
    · simp only [ite_eq_left hb]
      exact XY.continuous_re.comp (continuous_apply _)
    · simp only [ite_eq_right hb]
      exact XY.continuous_im.comp (continuous_apply _)
  · intro σ τ hh
    simp only [hh _ hi]

private theorem crossing_value (hs : s ≤ 1) (e : Edge L B H)
    (h : ¬ inside s u v e) (h' : ¬ inside s u v (back s e)) (σ : SpinTable L B) :
    energy u v e σ =
      XY.re (σ (chosen s u v e) / σ (flip L s B (chosen s u v e))) := by
  have he := outside_edge hs u v e h h'
  unfold energy chosen
  split
  · rw [he]
  · rw [← he, flip_flip s (start u e), real_comm]

theorem split_edge (hs : s ≤ 1) (β : ℝ) (e : Edge L B H) (σ : SpinTable L B) :
    β * energy u v e σ = part s u v β e σ +
      part s u v β (back s e) (σ ∘ flip L s B) +
      β * ∑ i : Bool, feature s u v (e,i) σ * feature s u v (e,i) (σ ∘ flip L s B) := by
  have he := energy_flip s u v (back s e) σ
  rw [back_back s e] at he
  rw [Fintype.sum_bool]
  by_cases h : inside s u v e
  · by_cases h' : inside s u v (back s e) <;>
      simp [part,feature,back_back s e,h,h',he]
    ring
  by_cases h' : inside s u v (back s e)
  · simp [part,feature,back_back s e,h,h',he]
  simp only [part,feature,h,h',or_self,ite_false,ite_true,Bool.false_eq_true,
    Function.comp_apply,zero_add]
  rw [crossing_value s u v hs e h h' σ, XY.real_div]

theorem factor [Fintype H] (hs : s ≤ 1) (β : ℝ) (σ : SpinTable L B) :
    weight L u v β σ = interior s u v β σ * interior s u v β (σ ∘ flip L s B) *
      Real.exp (β * ∑ i, feature s u v i σ * feature s u v i (σ ∘ flip L s B)) := by
  have he : (∑ e, part s u v β e (σ ∘ flip L s B)) =
      ∑ e, part s u v β (back s e) (σ ∘ flip L s B) :=
    (Equiv.sum_comp (edgeFlip L s B H) (fun e => part s u v β e (σ ∘ flip L s B))).symm
  rw [interior,interior,he, ← Real.exp_add, ← Real.exp_add,
    Fintype.sum_prod_type (fun i : Edge L B H × Bool =>
      feature s u v i σ * feature s u v i (σ ∘ flip L s B)),
    Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact congrArg Real.exp (Finset.sum_congr rfl fun e _ => split_edge s u v hs β e σ)

theorem diagonal_positive [Fintype H] (hs : s ≤ 1) {β : ℝ} (hb : 0 ≤ β)
    {F : SpinTable L B → ℝ} (hF : Test (half L s B) F) :
    0 ≤ form (weight L u v β) (flip L s B) F F :=
  positive (flip_flip s) (common_fixed hs) hb (Twist.continuous_graphWeight _ _ _)
    (fun _ => (Real.exp_pos _).le) (interior_test s u v β) (feature_test s u v hs)
    (factor s u v hs β) hF

theorem mirror_square [Fintype H] (hs : s ≤ 1) {β : ℝ} (hb : 0 ≤ β)
    {F G : SpinTable L B → ℝ} (hF : Test (half L s B) F) (hG : Test (half L s B) G) :
    form (weight L u v β) (flip L s B) F G ^ 2 ≤
      form (weight L u v β) (flip L s B) F F * form (weight L u v β) (flip L s B) G G :=
  form_square (flip_flip s) (weight_flip s u v β) (Twist.continuous_graphWeight _ _ _)
    (fun _ ht => diagonal_positive s u v hs hb ht) hF hG

end Convex

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Period
end
