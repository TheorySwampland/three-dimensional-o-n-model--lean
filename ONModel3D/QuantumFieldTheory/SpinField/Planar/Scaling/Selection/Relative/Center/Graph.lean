module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Center.Section
import Mathlib.Tactic.Abel

/-! Solve the potential equation and the neutral step together.
A single auxiliary remainder supplies both the complementary
coefficient and the drift. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Center

open Reference.Action Reference.Action.Series MvPowerSeries

variable {ι : Type} [Fintype ι] [DecidableEq ι] {E : Type*} [AddCommGroup E] [Module ℝ E]
    {P G : Module.End ℝ E} {U : ι → E} {J : ι → E →ₗ[ℝ] ℝ}
    {N : Series ι E → Series ι E} {r s : Series ι E} {n : ℕ}

structure Nonlinear (N : Series ι E → Series ι E) : Prop where
  flat : ∀ x, term 0 x = 0 → Flat (N x)
  gain : ∀ x y, term 0 x = 0 → term 0 y = 0 → ∀ n, Same n x y → Same (n+1) (N x) (N y)

structure Graph (U : ι → E) (J : ι → E →ₗ[ℝ] ℝ)
    (update : Series ι E → Series ι E) (W : Series ι E) (F : ι → MvPowerSeries ι ℝ) : Prop where
  origin : term 0 W = 0
  tangent : ∀ i, term (Finsupp.single i 1) W = U i
  normal : ∀ i, evaluate (J i) W = X i
  zero : ∀ i, constantCoeff (F i) = 0
  flat : ∀ i j, constantCoeff (pderiv j (F i)) = 0
  equation : update W = change (step F) W

def bending (G : Module.End ℝ E) (J : ι → E →ₗ[ℝ] ℝ) (r : Series ι E) :=
  change (step (response J r)) (linear G r) - linear G r

theorem bending_gain (G : Module.End ℝ E) (J : ι → E →ₗ[ℝ] ℝ)
    (hr : Flat r) (hs : Flat s) (h : Same n r s) :
    Same (n+1) (bending G J r) (bending G J s) := by
  have h₁ := change_test (response_zero J hr) (response_deriv J hr) (h.linear G)
  have h₂ := change_argument (n := n) (step_zero (response_zero J hr))
    (step_zero (response_zero J hs)) (fun i d hd => by
      rw [step,step,map_add,map_add,response,response,evaluate_coeff,evaluate_coeff,h d hd])
    (flat_linear hs G)
  exact h₁.trans (h₂.sub (same_refl _ _))

theorem bending_flat (G : Module.End ℝ E) (J : ι → E →ₗ[ℝ] ℝ)
    (hr : Flat r) : Flat (bending G J r) := by
  have h : Same 1 r 0 := fun d hd => hr d (hd.trans (by decide))
  have he := bending_gain G J hr (same_refl 2 0) h
  have hz : bending G J 0 = 0 := by rw [bending,map_zero,map_zero,sub_zero]
  rwa [hz] at he

theorem graph (h : Splits P U J G) (hN : Nonlinear N) :
    ∃ W F, Graph U J (fun x => linear P x + N x) W F := by
  let w (r : Series ι E) := modes U X + linear G r
  let H (r : Series ι E) := N (w r) - bending G J r
  have hw (r : Series ι E) (hr : Flat r) : term 0 (w r) = 0 := by
    unfold w
    rw [map_add,modes_zero,flat_initial (flat_linear hr G),zero_add]
  have hf (r : Series ι E) (hr : Flat r) : Flat (H r) := by
    simpa only [sub_zero] using (hN.flat (w r) (hw r hr)).sub (bending_flat G J hr)
  have hg (r s : Series ι E) (hr : Flat r) (hs : Flat s) (n) (he : Same n r s) :
      Same (n+1) (H r) (H s) :=
    (hN.gain _ _ (hw r hr) (hw s hs) n ((same_refl _ _).add (he.linear G))).sub
      (bending_gain G J hr hs he)
  obtain ⟨r,hr,hH⟩ := stabilize H hf hg
  refine ⟨w r,response J r,hw r hr,?_,h.normal r,response_zero J hr,response_deriv J hr,?_⟩
  · intro i
    unfold w
    rw [map_add,modes_first,term_linear,hr _ (by simp),map_zero,map_zero,add_zero]
  have hn : N (w r) = r + bending G J r := sub_eq_iff_eq_add.mp hH
  have hu : linear P (linear G r) = linear G r - (r - modes U (response J r)) := by
    rw [← h.solve r,sub_sub_cancel]
  rw [hn,bending]
  unfold w
  rw [map_add,h.linear_modes,hu,map_add,change_modes U (response_zero J hr)]
  abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Center
end
