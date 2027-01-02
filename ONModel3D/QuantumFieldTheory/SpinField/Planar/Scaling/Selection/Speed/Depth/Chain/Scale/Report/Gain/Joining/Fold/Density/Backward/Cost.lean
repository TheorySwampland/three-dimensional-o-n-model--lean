module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Potential.Cell.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Advance.Common

/-! One norm and spatial order suffice for the ordinary and signed rows through a prescribed degree. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Backward

open Filter Finset Reference MeasureTheory NonGaussian
open Actual
open Actual.Update.Power (Pair extract)
open Actual.Jet (point layers following Tame input Fields Laws Solvers)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Reading (positive)
open Meet.Green (discount discount_pos)
open Potential.Posterior (Uniform Envelope)
open Potential.Center (corrected)
open Arm (Sampling)
open Real (exp)
open scoped Classical

variable {A X : Type} [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {N m : ℕ}
    {K : Channel (width m) A} {κ r₀ : ℝ}
    {β : Group3 →* Equiv.Perm A} {hc : Meet.Mixing.Interior K} {hκ : 0 < κ}
    {D : Detector A X} {hN : D.sites ⊆ box N} {u : ∀ n, Sampling X (n+1)}
    {q : ℕ → ℕ → Letters A} {hq : ∀ s i, Lower (q s i) κ} {hh : ∀ s i, Homogeneous (q s i)}
    {l : Filter ℕ} {R S : ℕ → ℕ} {hs : ∀ s, N ≤ S s}
    {Y V : Fields X q} {F T : Laws A X S} {w : Solvers q S X} {ξ : X}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {η : ℝ}

variable (b : Jet.Series l R β hc hκ hq hh D hN hs u w r₀ Y F)
    (h : Potential.Column l R β hc hκ hq hh D hN hs ξ Y F V T)

open Actual.Ancestor.Advance (common_cost)
open Meet.Green (discount_one)
open Reverse (Cost)

include b h

theorem costs (k : ℕ) :
    ∃ t a : ℕ, 2 ≤ t ∧ ∀ γ > (0:ℝ), ∃ C ≥ (1:ℝ), ∀ᶠ s in l, ∀ x, ‖x‖ ≤ 1 →
      ∀ i < 2*R s, ∀ j < k,
        Cost (q s (i+1)) t a (C*discount γ (i-R s)) (F s x j (i+1)) ∧
        Cost (q s (i+1)) t a (C*discount γ (i-R s)) (T s x j (i+1)) := by
  induction k with
  | zero =>
    exact ⟨2,0,le_rfl,fun _ _ => ⟨1,le_rfl,.of_forall fun _ _ _ _ _ j hj =>
      (Nat.not_lt_zero j hj).elim⟩⟩
  | succ k ih =>
    obtain ⟨t,a,ht,hw⟩ := ih
    obtain ⟨z,d,_,ht'⟩ := Potential.Cell.tame_input b h k
    obtain ⟨u,e,_,h₁⟩ := (b.stage k).tame b.built
    obtain ⟨_,_,h₂⟩ := h₁ 2 le_rfl
    obtain ⟨_,_,h₃⟩ := ht' 2 le_rfl
    refine ⟨max t (max u z),max a (max e d),ht.trans (le_max_left _ _),fun γ hγ => ?_⟩
    obtain ⟨C,hC,hv⟩ := hw γ hγ
    obtain ⟨B,hB,h₂⟩ := h₂ γ hγ
    obtain ⟨D,hD,h₃⟩ := h₃ γ hγ
    refine ⟨C+(B+D),hC.trans (le_add_of_nonneg_right (by positivity)),?_⟩
    filter_upwards [hv,h₂,h₃] with s hv h₂ h₃ x hx i hi j hj
    have hp := discount_pos γ ((i:ℤ)-R s)
    have hC' := zero_le_one.trans hC
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj|rfl
    · have hh := hv x hx i hi j hj
      exact ⟨hh.1.mono (by positivity) (le_max_left ..) (le_max_left ..)
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hp.le),
        hh.2.mono (by positivity) (le_max_left ..) (le_max_left ..)
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hp.le)⟩
    exact ⟨(h₂ x hx i hi).row.mono (by positivity)
      ((le_max_left ..).trans (le_max_right ..)) ((le_max_left ..).trans (le_max_right ..))
      (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right hD.le).trans
        (le_add_of_nonneg_left hC')) hp.le),
      (h₃ x hx i hi).row.mono (by positivity)
      ((le_max_right ..).trans (le_max_right ..)) ((le_max_right ..).trans (le_max_right ..))
      (mul_le_mul_of_nonneg_right ((le_add_of_nonneg_left hB.le).trans
        (le_add_of_nonneg_left hC')) hp.le)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Backward
end
