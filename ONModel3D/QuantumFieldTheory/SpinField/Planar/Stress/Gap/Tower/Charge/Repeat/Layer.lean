module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Repeat.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Linear

/-! # Three concentric transition layers -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Repeat

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction
open WardFlux.Single (Killing)
open scoped Topology ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n : ℕ → ℕ}
    {ι : Type} {Y : ι → PointSource n} {H : PointSource.Collection ι}
    {τ : Fin 3 × Fin 3 → ι} {m : ℕ} {l : Fin m → ι} {y : Config 2 m}
    {V W : Point 2 → Point 2} {f g k : Point 2 → ℝ} {x u : Point 2}

/-- The first cutoff surrounds the second. On each transition
layer the opposing cutoff is constant on an open neighbourhood. -/
structure Surrounds (f g : Point 2 → ℝ) : Prop where
  outside : ∀ p ∈ tsupport (fderiv ℝ f), g =ᶠ[𝓝 p] fun _ => 0
  inside : ∀ p ∈ tsupport (fderiv ℝ g), f =ᶠ[𝓝 p] fun _ => 1

theorem Surrounds.left (h : Surrounds f g) : Apart f g := fun p hp => ⟨0,h.outside p hp⟩
theorem Surrounds.right (h : Surrounds f g) : Apart g f := fun p hp => ⟨1,h.inside p hp⟩

open Visitor.Global (scaled window_one window_zero scaled_support)

theorem scaled_surrounds (p : Point 2) {r R : ℝ} (hr : 0 < r) (hR : 0 < R)
    (hs : 2*r < R) : Surrounds (scaled p R) (scaled p r) where
  outside x hx := by
    have h : R ≤ radius (x-p) := le_of_not_gt fun h =>
      inactive (f := scaled p R) (x := x) (c := 1) (window_one hR h) hx
    exact window_zero hr (hs.trans_le h)
  inside x hx :=
    window_one hR (lt_of_le_of_lt (scaled_support p hr (tsupport_fderiv_subset ℝ hx)) hs)

theorem three_layers (hy : Function.Injective y) (i : Fin m) :
    ∃ f g k : Point 2 → ℝ, Isolates y i f ∧ Isolates y i g ∧ Isolates y i k ∧
      Surrounds f g ∧ Surrounds g k := by
  have hh (R : ℝ) (hR : 0 < R) :
      ∃ r : ℝ, Isolates y i (scaled (y i) r) ∧ 0 < r ∧ 2*r < R := by
    have ht : Tendsto (fun t : ℝ => 2*t) (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero] using
        (show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).const_mul 2
    exact ((isolated_small hy i).and
      ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).and
        (ht.eventually_lt_const hR))).exists
  obtain ⟨R,hf,hR,_⟩ := hh 1 one_pos
  obtain ⟨r,hg,hr,h₁⟩ := hh R hR
  obtain ⟨s,hk,hs,h₂⟩ := hh r hr
  exact ⟨_,_,_,hf,hg,hk,scaled_surrounds _ hr hR h₁,scaled_surrounds _ hs hr h₂⟩

/-- On the middle transition layer the outer cutoff minus the
inner cutoff isolates the newly inserted stress. -/
theorem shell_difference {i : Fin m} (hf : Isolates y i f) (hk : Isolates y i k)
    (h : Surrounds f g) (h' : Surrounds g k) (hx : x ∈ tsupport (fderiv ℝ g)) :
    Isolates (Fin.cons x y) 0 (f-k) where
  smooth := hf.smooth.sub hk.smooth
  compact := hf.compact.sub hk.compact
  here := by
    rw [Fin.cons_zero]
    filter_upwards [h.inside x hx,h'.outside x hx] with q hq hq'
    simp only [Pi.sub_apply,hq,hq',sub_zero]
  there := by
    intro j hj
    cases j using Fin.cases with
    | zero => exact (hj rfl).elim
    | succ j =>
      rw [Fin.cons_succ]
      filter_upwards [hf.agree hk j] with q hq
      rw [Pi.sub_apply,hq,sub_self]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Repeat
end
