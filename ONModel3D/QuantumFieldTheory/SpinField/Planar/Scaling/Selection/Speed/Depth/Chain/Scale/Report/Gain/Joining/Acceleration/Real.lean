module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Selection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Stationary
import Mathlib.Tactic.Linarith

/-! Obtain the real unlabelled activity from the high-band
profile. The price of the finite letter menu may depend on the
chosen block. All its weights remain at least one half. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration

open Filter
open scoped Topology

open Network.Flow Network.Flow.Slot Calibration.High

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {F : Frame κ} {u γ : ℝ} {η : Wide} {h : Room F u η γ} {p : Placement F u}
    {H U : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup U] [NormedSpace ℝ U] (m : Panel h p H U)

local notation "E" => Mass F u

variable {M : ℕ} {B K d : ℝ} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

structure Law {m : Panel h p H U} {I : Type} [Fintype I] {b K : ℝ} {k : ℕ}
    (w : Child m I b K k) (n : ℕ) (start : P → U → E) (advance : P → E → E) : Prop where
  initial : HasStrictFDerivAt (Function.uncurry start) (fderiv ℝ (Function.uncurry start) 0) 0
  layer : HasStrictFDerivAt (Function.uncurry advance) (fderiv ℝ (Function.uncurry advance) 0) 0
  menu : ∀ x, fderiv ℝ (Function.uncurry start) 0 (0,x) = w.J x
  linear : ∀ x, fderiv ℝ (Function.uncurry advance) 0 (0,x) = w.step n x
  base : start 0 0 = 0
  zero : ∀ᶠ t in 𝓝 (0:P), advance t 0 = 0

theorem realize (hB : 1 < B) (hr : m.a*γ = B^d) (hd : (M:ℝ)+4 < d)
    (hK : 0 ≤ K) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∃ θ ∈ Set.Ioo (0:ℝ) (((B^n)^(M+1))⁻¹),
      ∀ (I : Type) [Fintype I] (w : Child m I (B^n) K k)
        (start : P → U → E) (advance : P → E → E), Law w n start advance →
        ∃ A > (0:ℝ), ∀ R : ℝ, ∀ᶠ t in 𝓝 (0:P), ∃ (v : U) (X : ℕ → E),
          ‖v‖ ≤ A*‖t‖ ∧ (∀ j, ‖X j‖ ≤ A*‖t‖*θ^j) ∧
          X 0 = start t v ∧ (∀ j, X (j+1) = advance t (X j)) ∧
          ∀ ℓ : U →L[ℝ] ℝ, ‖ℓ‖ ≤ R → 1/2 ≤ 1 + ℓ v := by
  let _ : FiniteDimensional ℝ U := m.finite
  let _ : CompleteSpace U := FiniteDimensional.completeSpace ℝ U
  obtain ⟨C,D,hh⟩ := prepare m hB hr hd hK k
  filter_upwards [hh] with n hn
  refine ⟨rate (B^n) D d,⟨hn.1.rate_pos,hn.1.fast⟩,fun I _ w start advance hw => ?_⟩
  obtain ⟨a,ha,hj,_,_,ht⟩ := hn.2 I w
  obtain ⟨L,hl⟩ := stationary ha hw.initial hw.layer
    (fun x => by rw [hw.menu,hj]) (fun j x => by rw [hw.linear,ht]) hw.base hw.zero
  obtain ⟨A,hA,he⟩ := solve hn.1 hl
  refine ⟨A,hA,fun R => ?_⟩
  have hu : Tendsto (fun t : P => R*(A*‖t‖)) (𝓝 0) (𝓝 0) := by
    simpa using ((continuous_norm.tendsto (0:P)).const_mul A).const_mul R
  filter_upwards [he,hu.eventually_le_const (by norm_num : (0:ℝ) < 1/2)] with t hc ht
  obtain ⟨v,X,hv,hx,h₀,h₁⟩ := hc
  refine ⟨v,X,hv,hx,h₀,h₁,fun ℓ hℓ => ?_⟩
  have hb := (ℓ.le_opNorm v).trans
    ((mul_le_mul hℓ hv (norm_nonneg _) ((norm_nonneg _).trans hℓ)).trans ht)
  rw [Real.norm_eq_abs] at hb
  linarith only [(abs_le.mp hb).1]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration
end
