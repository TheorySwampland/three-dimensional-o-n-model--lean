module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Boundary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Template

/-! A dual criterion for the comparison. All its lattice inequalities
involve only unprojected observables. The improved bound is required
only for wall tests annihilating the original heat bond. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond

open Critical Filter MeasureTheory
open NonGaussian (betaChi)
open scoped InnerProductSpace Topology

/-- Two correlation estimates against the actual boundary spins.
There is no projection or choice of proportionality coefficient here. -/
def Control (ν : State) (a : ℝ) (n : ℕ) (Y : Observable) (B δ : ℝ) : Prop :=
  ∀ G : Observable, Boundary a n G →
    (∫ σ, Y σ * G σ ∂ν.toMeasure) ^ 2 ≤ B ^ 2 * ∫ σ, G σ ^ 2 ∂ν.toMeasure ∧
    ((∫ σ, Unit.U ν 0 σ * G σ ∂ν.toMeasure) = 0 →
      (∫ σ, Y σ * G σ ∂ν.toMeasure) ^ 2 ≤ δ ^ 2 * ∫ σ, G σ ^ 2 ∂ν.toMeasure)

variable {ν : State} {S : LatticeFamily} {hS : IsRawField S} {f : RealTest}
    {Q : FieldLaw 2} {u : ℕ → ℕ} {hup : ∀ i, 0 < u i}
    {L : Line Q} {a b B δ : ℝ} {W : Test} {n : ℕ} {hn : 0 < n}

private theorem second (ν : State) (G : Observable) :
    (∫ σ, G σ ^ 2 ∂ν.toMeasure) = ‖ContinuousMap.toLp 2 ν.toMeasure ℝ G‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ContinuousMap.inner_toLp]
  simp only [starRingEnd_apply, star_trivial, sq]

private theorem cancel_sq {x : Vector ν} (h : (‖x‖ ^ 2) ^ 2 ≤ B ^ 2 * ‖x‖ ^ 2) :
    ‖x‖ ^ 2 ≤ B ^ 2 := by
  rcases (sq_nonneg ‖x‖).eq_or_lt with he | hp
  · exact he.symm.trans_le (sq_nonneg _)
  rw [sq (‖x‖ ^ 2)] at h
  exact le_of_mul_le_mul_right h hp

theorem Control.norm (h : Control ν a n (sample ν hS f (reciprocal n hn) W) B δ)
    (hν : IsFreeBoundaryState betaChi ν) (hb : 0 < b) (ha : 4*b < a) (hW : Annular b W) :
    ‖window ν hS f n hn a W‖ ^ 2 ≤ B ^ 2 := by
  have hg := boundary_response (ν := ν) (hS := hS) (f := f) hn hb ha hW
  have ht := (h _ hg).1
  rw [← hg.window hν hS f hn W, second] at ht
  change ⟪window ν hS f n hn a W, window ν hS f n hn a W⟫_ℝ ^ 2 ≤
    B ^ 2 * ‖window ν hS f n hn a W‖ ^ 2 at ht
  rw [real_inner_self_eq_norm_sq] at ht
  exact cancel_sq ht

/-- Remove the component along the true bond inside the wall space.
The residual is itself a permissible annihilating test. -/
theorem Control.residual (h : Control ν a n (sample ν hS f (reciprocal n hn) W) B δ)
    (hν : IsFreeBoundaryState betaChi ν) (hb : 0 < b) (ha : 4*b < a) (hW : Annular b W)
    (hr : 1 < width a n) :
    ∃ c : ℝ, ‖window ν hS f n hn a W - c • P ν (width a n) 0‖ ^ 2 ≤ δ ^ 2 := by
  let x := window ν hS f n hn a W
  let y := P ν (width a n) 0
  let c := ⟪y,x⟫_ℝ / ‖y‖ ^ 2
  let G := response ν hS f n hn a W - c • wall ν (width a n) 0
  have hg : Boundary a n G :=
    (boundary_response hn hb ha hW).sub_smul (boundary_bond ν hr) c
  have he : ContinuousMap.toLp 2 ν.toMeasure ℝ G = x - c • y := by
    unfold G
    rw [map_sub, map_smul]
    rfl
  have hy : 0 < ‖y‖ := D_pos hν _
  have hz : ⟪y,x - c • y⟫_ℝ = 0 := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ (sq_pos_of_pos hy).ne').symm
  have hx : ⟪x,x - c • y⟫_ℝ = ‖x - c • y‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, real_inner_smul_left, hz, mul_zero, sub_zero]
  have ht := (h G hg).2
  rw [← hg.heat hν, ← hg.window hν hS f hn W, second, he] at ht
  have hh := ht hz
  change ⟪x, x - c • y⟫_ℝ ^ 2 ≤ δ ^ 2 * ‖x - c • y‖ ^ 2 at hh
  rw [hx] at hh
  exact ⟨c,cancel_sq hh⟩

/-- The inner template may depend on the desired accuracy. The radius
of its support is small compared with the outer annulus. -/
def Estimate (ν : State) (hS : IsRawField S) (f : RealTest)
    (hup : ∀ i, 0 < u i) (L : Line Q) : Prop :=
  ∀ a : ℝ, 0 < a → ∀ ε : ℝ, 0 < ε → ∃ (b : ℝ) (W F : Test) (B : ℝ),
    0 < b ∧ 4*b < a ∧ b < ε*a ∧ Annular b W ∧ Annular a F ∧
    ‖L.sphere a - probe Q F‖ < ε ∧
    B^2 - 2 * ⟪probe Q W, probe Q F⟫_ℝ + ‖probe Q F‖ ^ 2 < ε ^ 2 ∧
    ∀ᶠ i in atTop, Control ν a (u i)
      (sample ν hS f (reciprocal (u i) (hup i)) W) B (ε / 2)

theorem Estimate.comparison (h : Estimate ν hS f hup L) (hν : IsFreeBoundaryState betaChi ν)
    (hu : Tendsto u atTop atTop) : Comparison ν hS f hup L := by
  intro a ha ε hε
  obtain ⟨b,W,F,B,hb,hba,hbε,hW,hF,he,h₁,h₂⟩ := h a ha ε hε
  refine ⟨b,W,F,B^2,hb,hba,hbε,hW,hF,he,h₁,
    h₂.mono fun _ hh => hh.norm hν hb hba hW,?_⟩
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hu
  filter_upwards [h₂,(ht.const_mul_atTop ha).eventually_gt_atTop 4] with i hi hj
  have hr : 1 < width a (u i) := (lt_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
    (by simpa only [Function.comp_apply, one_mul] using hj)
  obtain ⟨c,hc⟩ := hi.residual hν hb hba hW hr
  exact ⟨c,(le_of_sq_le_sq hc (half_pos hε).le).trans_lt (half_lt_self hε)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond
end
