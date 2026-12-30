module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Interior.Control
import Mathlib.Tactic.Positivity

/-! Sum the feedback on a single specified panel. A homogeneous
interval suffices because the signed tests use moments of the right law. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Interior

open Finset MeasureTheory Reference
open Meet.Reading (Hilbert positive project)
open Recovery.Layer.Band
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Interior (pairing Interval)
open UniqueCFT.Report (Law)
open scoped Classical
open Real (exp log)
open Reverse (normAt lift center predict Test)
open NonGaussian

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : ℕ → Letters A} {hh : ∀ i, Homogeneous (q i)} {V : ℕ → ∀ r, Word A r → ℝ}
    {t k l m : ℕ} {d D γ S : ℝ}

theorem lower (h : Feedback.Represented hh k m d D t γ S V) (hl : l ≤ k) :
    Feedback.Represented hh l m d D t γ S V := by
  intro i hi
  obtain ⟨hv,w,hw,⟨c,e,b,he,hb,heq⟩,hM⟩ := h i hi
  have h₀ := Nat.mul_le_mul_left 2 hl
  refine ⟨hv.mono h₀ le_rfl le_rfl,w,hw.mono h₀ le_rfl le_rfl,
    ⟨c,e,b,he,fun j => (hb j).mono h₀ le_rfl le_rfl,heq⟩,fun M => ?_⟩
  refine le_trans ?_ (hM M)
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
    (Reverse.normAt_mono (q i) h₀ (w j)) (by positivity)

private theorem radius {N s : ℕ} {H y : ℝ} (h : N ≤ s)
    (hs : H*(1+(N:ℝ)+(1-log y)) ≤ s) :
    ∃ U : ℕ → ℕ, (∀ j, j ≤ U j) ∧ (∀ j : ℕ, H*(1+(j:ℝ)+(1-log y)) ≤ U j) ∧ U N = s := by
  let w (j : ℕ) := H*(1+(j:ℝ)+(1-log y))
  refine ⟨fun j => max s (max j ⌈w j⌉₊),fun j =>
    (le_max_left _ _).trans (le_max_right _ _),fun j => ?_,?_⟩
  · exact (Nat.le_ceil (w j)).trans
      (Nat.cast_le.mpr ((le_max_right _ _).trans (le_max_right _ _)))
  exact max_eq_left (max_le h (Nat.ceil_le.mpr hs))

theorem series {ν : ProbabilityMeasure (SpinConfiguration 2)} (hν : IsFreeBoundaryState betaChi ν) :
    ∃ η > (0:ℝ), ∃ L : ℕ, ∃ γ₀ > (0:ℝ), ∀ d > (0:ℝ), ∀ r a₀ : ℕ,
    ∀ C₀ > (0:ℝ), ∃ C > (0:ℝ), ∃ H ≥ (1:ℝ),
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
      {K : Channel (width r) A} {κ ε δ y γ S : ℝ} {t j a k N s : ℕ} {q : ℕ → Letters A}
      (hc : Meet.Mixing.Interior K) (hκ : 0 < κ) (hI : Interval ν hc κ ε L t j a δ q q)
      (h : N ≤ s), (0:Site) ∉ K.cell → 0 < r → ε ≤ η → 0 < y → y ≤ 1 →
      (t:ℝ) ≤ C₀*(1-log y) → H*(1+(N:ℝ)+(1-log y)) ≤ s →
      2 ≤ k → γ ≤ γ₀ → 0 ≤ S → ∀ (hh : ∀ i, Homogeneous (q i)) (V : ℕ → ∀ r, Word A r → ℝ),
      Feedback.Represented hh k 27 d (y^(-(a₀:ℝ))) t γ S V →
      ∀ f : Test A N, normAt (q 0) 2 f ≤ 1 → (∀ x, |f x| ≤ y^(-((3:ℕ):ℝ))) →
      |∑ i ∈ range t, charge hc hκ hI.right s V i (Spatial.clipped hc hκ hI.right h f i)| ≤
        (1+(N:ℝ))^4*(C*(S+y^2)) := by
  obtain ⟨η,hη,L,h⟩ := Feedback.tested hν
  obtain ⟨γ₀,hγ₀,h⟩ := h 2 le_rfl
  refine ⟨η,hη,L,γ₀,hγ₀,fun d hd r a₀ C₀ hC₀ => ?_⟩
  obtain ⟨C,hC,H,hH,h⟩ := h d hd r 27 3 a₀ C₀ hC₀
  refine ⟨C,hC,H,hH,?_⟩
  intro A _ _ _ _ K κ ε δ y γ S t j a k N s q hc hκ hI hs ho hr hε hy hy' ht hsize hk hγ hS
    hh V hv f hf hb
  obtain ⟨U,hU,hU',heq⟩ := radius hs hsize
  subst s
  let g := fun i => sharpen (q i) (q i) 0 - V i
  have he : (fun i => Relative.variation (q i) (q i) 0 (g i)) = V := by
    funext i
    exact sub_sub_cancel _ _
  have hv' := Spin.Sweep.larger (lower hv hk) hS le_rfl hγ
  have hu := h hc hκ hI ho hr hε hy hy' ht U hU hU' hh
    (f := fun _ => 0) (g := g) hS (by rw [he]; exact hv') N f
    (Reverse.unit_moment (positive (hI.right 0) hκ) hf) hb
  have he' := fun i => congrFun he i
  simp only [Chain.Scale.Report.Gain.Interior.series,Relative.energies,he'] at hu
  exact hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Interior
