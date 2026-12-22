module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.CutRotation
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.OppositeAxes

/-! Four labelled insertions under a common internal rotation. The
decomposition of the fourth moment in `switch/identity.md`, (3), needs
only the exchange of two axes and a rotation through π/4. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge

open Critical Critical.Cut Filter MeasureTheory StatisticalMechanics.PhaseDiagram

variable {N : ℕ+} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}

private theorem integral_rotation_cancel (hs : IsSpinSymmetric ν)
    (U V : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N)
    {F G : SpinConfiguration N → ℝ} (hf : Continuous F) (hg : Continuous G)
    (he : ∀ σ, F σ + F (rotate U σ) = G σ - G (rotate V σ)) :
    (∫ σ, F σ ∂ν.toMeasure) = 0 := by
  have hi {H : SpinConfiguration N → ℝ} (hc : Continuous H) : Integrable H ν.toMeasure :=
    hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  have heq : (∫ σ, F σ + F (rotate U σ) ∂ν.toMeasure) =
      ∫ σ, G σ - G (rotate V σ) ∂ν.toMeasure :=
    integral_congr_ae (Eventually.of_forall he)
  have hu : Integrable (fun σ => F (rotate U σ)) ν.toMeasure :=
    hi (hf.comp (rotateConfig U).continuous)
  have hv : Integrable (fun σ => G (rotate V σ)) ν.toMeasure :=
    hi (hg.comp (rotateConfig V).continuous)
  rw [integral_add (hi hf) hu,
    integral_sub (hi hg) hv,
    hs.integral_rotate U hf,hs.integral_rotate V hg] at heq
  linarith only [heq]

/-- Separate the three mixed terms before applying any comparison. -/
theorem axis_four_identity (hs : IsSpinSymmetric ν) (hij : i ≠ j) (a b c d : Site) :
    (∫ σ, cross i i a b σ * cross i i c d σ ∂ν.toMeasure) =
      (∫ σ, cross i i a b σ * cross j j c d σ ∂ν.toMeasure) +
      (∫ σ, cross i i a c σ * cross j j b d σ ∂ν.toMeasure) +
      (∫ σ, cross i i a d σ * cross j j b c σ ∂ν.toMeasure) := by
  let U := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j)
  have hu (σ : SpinConfiguration N) (x : Site) : (rotate U σ x).val i = (σ x).val j := by
    change (σ x).val (Equiv.swap i j i) = _
    rw [Equiv.swap_apply_left]
  have hv (σ : SpinConfiguration N) (x : Site) : (rotate U σ x).val j = (σ x).val i := by
    change (σ x).val (Equiv.swap i j j) = _
    rw [Equiv.swap_apply_right]
  let P (k : Fin N) (x y z : Site) (σ : SpinConfiguration N) :=
    cross i i a x σ * cross k k y z σ
  let F (σ : SpinConfiguration N) :=
    P i b c d σ - (P j b c d σ + P j c b d σ + P j d b c σ)
  let G (σ : SpinConfiguration N) := realPart i j a b σ * realPart i j c d σ
  have hc (k : Fin N) (x y z : Site) : Continuous (P k x y z) :=
    (continuous_cross i i a x).mul (continuous_cross k k y z)
  have hf : Continuous F := (hc i b c d).sub
    (((hc j b c d).add (hc j c b d)).add (hc j d b c))
  have hg : Continuous G := (continuous_realPart i j a b).mul (continuous_realPart i j c d)
  have he : (∫ σ, F σ ∂ν.toMeasure) = 0 := by
    refine integral_rotation_cancel hs U (planeRotation hij (Real.pi/4)) hf hg fun σ => ?_
    simp only [G,rotate_realPart]
    simp only [F,P,Cut.realPart,sumCross,cross,hu,hv]
    ring
  have hi (k : Fin N) (x y z : Site) : Integrable (P k x y z) ν.toMeasure :=
    (hc k x y z).integrable_of_hasCompactSupport (.of_compactSpace _)
  have h1 := hi j b c d
  have h2 := hi j c b d
  have h3 := hi j d b c
  have h12 : Integrable (fun σ => P j b c d σ + P j c b d σ) ν.toMeasure := h1.add h2
  have h123 : Integrable (fun σ => P j b c d σ + P j c b d σ + P j d b c σ) ν.toMeasure :=
    h12.add h3
  unfold F at he
  rw [integral_sub (hi i b c d) h123,integral_add h12 h3,
    integral_add h1 h2,sub_eq_zero] at he
  exact he

/-- The component label can be changed simultaneously at all the specified sites. -/
theorem integral_axis_exchange (hs : IsSpinSymmetric ν) (i j : Fin N)
    {f : (Site → ℝ) → ℝ} (hf : Continuous f) :
    (∫ σ, f (fun x => (σ x).val i) ∂ν.toMeasure) =
      ∫ σ, f (fun x => (σ x).val j) ∂ν.toMeasure := by
  let U := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap i j)
  have hu (σ : SpinConfiguration N) (x : Site) : (rotate U σ x).val j = (σ x).val i := by
    change (σ x).val (Equiv.swap i j j) = _
    rw [Equiv.swap_apply_right]
  have hc : Continuous fun σ : SpinConfiguration N => f (fun x => (σ x).val j) :=
    hf.comp (continuous_pi fun x => (EuclideanSpace.proj j).continuous.comp (continuous_spin N x))
  simpa only [hu] using hs.integral_rotate U hc

theorem axis_pair_exchange (hs : IsSpinSymmetric ν) (i j : Fin N) (a b : Site) :
    (∫ σ, (σ a).val i * (σ b).val i ∂ν.toMeasure) =
      ∫ σ, (σ a).val j * (σ b).val j ∂ν.toMeasure :=
  integral_axis_exchange hs i j (f := fun t => t a * t b) (by fun_prop)

theorem axis_four_exchange (hs : IsSpinSymmetric ν) (i j : Fin N) (a b c d : Site) :
    (∫ σ, (σ a).val i * (σ b).val i * (σ c).val i * (σ d).val i ∂ν.toMeasure) =
      ∫ σ, (σ a).val j * (σ b).val j * (σ c).val j * (σ d).val j ∂ν.toMeasure :=
  integral_axis_exchange hs i j (f := fun t => t a * t b * t c * t d) (by fun_prop)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge
end
