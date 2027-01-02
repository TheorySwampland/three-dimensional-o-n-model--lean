module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Reference.Clip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Base.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Base.Sample
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Use the sparse two-point price for arbitrary integer reference distances in the larger box. The exponent is fixed before the error budget is chosen. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Axial

open Filter Finset PowerSeries WordJet TreeJet Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Real (exp)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m s j k : ℕ} {K : Channel (width m) A}
    {mark : Fin 2 → A → ℝ} {U : ℤ → Expansion ℕ A X}
    {l : Filter ℕ} {T : ℕ → ℕ}

omit [Fintype A] in
theorem pair_cost {u : Direction} {H D : ℝ} {S : Finset Site}
    (hH : 0 ≤ H) (hm : ∀ i y, |mark i y| ≤ H)
    (hu : testNorm k 1 u ≤ D) :
    PairCost mark u S k ((H*D)*(H*D)) := by
  intro i r t b
  have hD := (apply_nonneg ..).trans hu
  exact (map_mul_le_mul ..).trans (mul_le_mul (point_bound hH hm hu i r b)
    (point_bound hH hm hu i t b) (apply_nonneg ..) (mul_nonneg hH hD))

variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : ℕ × ℕ → Letters A} {V : ∀ (_ : ℕ) (j : ℕ), X → X → (↥(box (j^2)) → A) → Direction}

set_option maxHeartbeats 1200000 in
theorem price (hs : Base.Sample l T K mark U q V k) (B : ℕ) (hB : 10 ≤ B) :
    ∃ d₀ : ℕ, ∃ H : ℝ, ∀ᶠ z : ℕ × ℕ in late l T, ∀ x, ‖x‖ ≤ 1 →
      ∀ N : ℕ, (N:ℝ) ≤ exp (B*(z.2:ℝ)) → ∀ d ≥ d₀, d ≤ N →
      let g := Profile.test U z.1 (-(z.2:ℤ)) (pairTest mark d)
      0 < Profile.base g ∧ PairCost mark (reciprocal g x) (box N) k (exp (H*z.2)) := by
  obtain ⟨d₀,Z,hZ,hf⟩ := hs.floor
  let b := (B:ℝ)+1
  have hb : 0 < b := by unfold b; positivity
  refine ⟨d₀,2*((Base.power k:ℝ)+1)*b,?_⟩
  have h₀ : ∀ᶠ j : ℕ in atTop, ∀ i a, |mark i a| ≤ exp (b*j) :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ => Base.beyond hb _
  filter_upwards [late_high.eventually (eventually_ge_atTop 2),late_high.eventually h₀,
    late_high.eventually (Base.beyond hb 2),late_high.eventually (Base.beyond hb (Profile.rootCost k)),
    late_high.eventually (Base.beyond one_pos Z),hf,Base.price hs.price B k hB hb]
    with z hj hm h₂ hr hZ' hf hp x hx N hN d hd hd'
  intro g
  let F := exp (b*z.2)
  have h₁ := hf d hd
  have h₃ : Z*d ≤ F := by
    refine (mul_le_mul hZ' ((Nat.cast_le.mpr hd').trans hN) (Nat.cast_nonneg _) (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]
    unfold F b
    congr 1
    ring
  have h₄ := hp (hs.baseline _ _) x hx _ (Panel.axis_inside
    (hd'.trans (Nat.cast_le (α := ℝ) |>.mp (hN.trans (Nat.le_ceil _))))) (Base.pair_card hj d)
  have hu := Base.reciprocal_price (hs.baseline _ _) (hs.actual z) h₂ hr hm h₄
    (show Panel.RealLeg (q z) mark d F from ⟨h₁.1,h₁.2.trans h₃⟩)
  refine ⟨(Base.base_test (hs.actual z) (pairTest mark d)).symm ▸ h₁.1,?_⟩
  have he : exp (2*((Base.power k:ℝ)+1)*b*z.2) = (F*F^Base.power k)*(F*F^Base.power k) := by
    unfold F
    rw [← Real.exp_natCast_mul,← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  rw [he]
  exact pair_cost (Real.exp_pos _).le hm hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Axial
end
