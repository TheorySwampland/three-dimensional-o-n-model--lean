module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Tag.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Stair.Joint

/-! The physical input for an intermediate scale has only the
magnetic unit ratio and the auxiliary energy test. On that input,
the fixed coarse rule works both in the full state and in every
free box used to test the posterior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Tag

open MeasureTheory Filter Critical Layer.Match Layer.Band
open Layer.Band.Tree (combine)
open UniqueCFT.Report (Law)
local notation "Ω" => SpinConfiguration 2

variable {I J A : Type} [Fintype I] [Fintype J] [Fintype A]
    {ν : ProbabilityMeasure Ω} {ψ : RealTest} {f : I → RealTest}
    {R : Vector I → Law A} (hR : ∀ a, Continuous fun x => (R x).mass a)
    {e : Gain} {freq t η δ s₀ s₁ lo hi K : ℝ}

structure Ready (ν : ProbabilityMeasure Ω) (s₀ s₁ : ℝ) (g : J → RealTest) (m : ℕ)
    (z t : ℝ) (L : ℕ) : Prop where
  radius : 1 ≤ L
  ratio : Stair.multiplier ν m L z ∈ Set.Icc s₀ s₁
  accuracy : ∀ {π i}, Stair.Region π 0 (combine m L) i → Stair.Accurate ν π 0 (combine m L) g i t

theorem passes_of_calibrated (hν : IsFreeBoundaryState NonGaussian.betaChi ν)
    (h : Stair.Calibrated ν ψ e.val freq δ s₀ s₁ η (menu ψ f) Prod.snd (channel e R freq) t)
    (g : J → RealTest) :
    ∀ᶠ m : ℕ in atTop, ∀ z : ℝ,
      Passes ν ψ f R hR e freq g m z t η δ (Ready ν s₀ s₁ g m z t) := by
  filter_upwards [h.joint hν g] with m hm z
  intro L P hr hp
  have hu (V : Finset Site) := hm (V := V) hr.radius hp hr.ratio
    (fun _ _ hπ => hr.accuracy hπ) (channel_continuous e R freq hR)
  exact ⟨(hu ∅).1,fun V => (hu V).2⟩

theorem range (hν : IsFreeBoundaryState NonGaussian.betaChi ν)
    (h : Stair.Uniform ν ψ e.val freq δ lo hi)
    (hl : 0 < lo) (hh : lo ≤ hi) (hs₀ : 0 < s₀) (hs₁ : s₀ ≤ s₁) (he : 0 < η)
    (f : I → RealTest) (hT : Draw.Stable (channel e R freq) K) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ ∀ {J : Type} [Fintype J] (g : J → RealTest),
    ∀ᶠ m : ℕ in atTop, ∀ z : ℝ,
      Passes ν ψ f R hR e freq g m z t η δ (Ready ν s₀ s₁ g m z t) := by
  obtain ⟨t,ht,ht',hc⟩ := h.calibrated hν hl hh hs₀ hs₁ he (menu ψ f) Prod.snd hT
  exact ⟨t,ht,ht',fun g => passes_of_calibrated hR hν hc g⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Tag
end
