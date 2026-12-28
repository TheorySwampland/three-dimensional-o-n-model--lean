module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Algebra

/-! # Absolute integrability on disjoint transition layers -/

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

/-- Each point of the first transition layer has a neighbourhood where
the second cutoff is constant. -/
def Apart (f g : Point 2 → ℝ) : Prop :=
  ∀ p ∈ tsupport (fderiv ℝ f), ∃ c : ℝ, g =ᶠ[𝓝 p] fun _ => c

theorem inactive {c : ℝ} (hc : f =ᶠ[𝓝 x] fun _ => c) : x ∉ tsupport (fderiv ℝ f) := by
  rw [notMem_tsupport_iff_eventuallyEq]
  filter_upwards [hc.eventuallyEq_nhds] with p hp
  rw [hp.fderiv_eq,fderiv_const_apply,Pi.zero_apply]

theorem vanishes (V : Point 2 → Point 2) (hx : x ∉ tsupport (fderiv ℝ f)) :
    weight V f x = 0 := by
  have h : fderiv ℝ f x = 0 := (notMem_tsupport_iff_eventuallyEq.mp hx).eq_of_nhds
  ext a b
  simp [weight,h]

theorem avoids (hf : Flat y f) (hx : x ∈ tsupport (fderiv ℝ f)) : x ∉ Set.range y := by
  rintro ⟨i,rfl⟩
  obtain ⟨_,hi⟩ := hf i
  exact inactive hi hx

theorem prepend (hy : Function.Injective y) (hf : Flat y f)
    (hx : x ∈ tsupport (fderiv ℝ f)) : Function.Injective (Fin.cons x y) :=
  Fin.cons_injective_iff.mpr ⟨avoids hf hx,hy⟩

theorem Apart.flat (h : Apart f g) (hg : Flat y g) (hx : x ∈ tsupport (fderiv ℝ f)) :
    Flat (Fin.cons x y) g := by
  intro i
  cases i using Fin.cases with
  | zero => rw [Fin.cons_zero]; exact h x hx
  | succ i => rw [Fin.cons_succ]; exact hg i

theorem Apart.separated (h : Apart f g) (hy : Function.Injective y)
    (hf : Flat y f) (hg : Flat y g)
    (hx : x ∈ tsupport (fderiv ℝ f)) (hu : u ∈ tsupport (fderiv ℝ g)) :
    Function.Injective (Fin.cons u (Fin.cons x y)) :=
  prepend (prepend hy hf hx) (h.flat hg hx) hu

/-- The two stresses are inserted in the order opposite to that of
integration. Each index pair represents the sum of two matrix units. -/
def pair (H : PointSource.Collection ι) (τ : Fin 3 × Fin 3 → ι)
    (l : Fin m → ι) (y : Config 2 m) (V : Point 2 → Point 2) (f : Point 2 → ℝ)
    (W : Point 2 → Point 2) (g : Point 2 → ℝ) (x u : Point 2) : ℝ :=
  ∑ a, ∑ b, weight V f x a b / 2 *
    T H τ (Fin.cons (τ (a,b)) l) (Fin.cons x y) (weight W g u) u

theorem left_zero (hx : x ∉ tsupport (fderiv ℝ f)) :
    pair H τ l y V f W g x u = 0 := by
  simp [pair,vanishes V hx]

theorem right_zero (hu : u ∉ tsupport (fderiv ℝ g)) :
    pair H τ l y V f W g x u = 0 := by
  simp [pair,vanishes W hu,T_zero]

private theorem double_continuous (y : Config 2 m) :
    Continuous (fun p : Point 2 × Point 2 =>
      (Fin.cons p.2 (Fin.cons p.1 y) : Config 2 (m+2))) := by
  refine continuous_pi fun i => ?_
  cases i using Fin.cases with
  | zero => simp only [Fin.cons_zero]; exact continuous_snd
  | succ i =>
    cases i using Fin.cases with
    | zero => simp only [Fin.cons_succ,Fin.cons_zero]; exact continuous_fst
    | succ i => simp only [Fin.cons_succ]; exact continuous_const

private theorem weight_continuous (hV : ContDiff ℝ ∞ V) (hf : ContDiff ℝ ∞ f)
    (a b : Fin 3) : Continuous (fun p => weight V f p a b / 2) :=
  ((((hf.continuous_fderiv (by simp)).clm_apply (continuous_const (y := axis a))).mul
    ((continuous_apply b).comp hV.continuous))).div_const 2

theorem pair_continuous (hj : PointSource.Joint ν Y H) (hy : Function.Injective y)
    (hV : ContDiff ℝ ∞ V) (hf : ContDiff ℝ ∞ f) (h₁ : Flat y f)
    (hW : ContDiff ℝ ∞ W) (hg : ContDiff ℝ ∞ g) (h₂ : Flat y g) (h : Apart f g) :
    Continuous (Function.uncurry (pair H τ l y V f W g)) := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  by_cases hx : p.1 ∈ tsupport (fderiv ℝ f)
  · by_cases hu : p.2 ∈ tsupport (fderiv ℝ g)
    · have hi := h.separated hy h₁ h₂ hx hu
      change ContinuousAt (fun q : Point 2 × Point 2 => pair H τ l y V f W g q.1 q.2) p
      unfold pair T
      refine tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun b _ => ?_
      refine ((weight_continuous hV hf a b).comp continuous_fst).continuousAt.mul ?_
      refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
      have hr := (hj.analytic (Fin.cons (τ (i,j)) (Fin.cons (τ (a,b)) l)) hi).continuousAt.comp
        (x := p) (f := fun q : Point 2 × Point 2 =>
          (Fin.cons q.2 (Fin.cons q.1 y) : Config 2 (m+2)))
        (double_continuous y).continuousAt
      exact ((weight_continuous hW hg i j).comp continuous_snd).continuousAt.mul hr
    refine (continuousAt_const (y := (0:ℝ))).congr ?_
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
      ((isClosed_tsupport _).isOpen_compl.mem_nhds hu)] with q hq
    exact (right_zero (u := q.2) (g := g) hq).symm
  refine (continuousAt_const (y := (0:ℝ))).congr ?_
  filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
    ((isClosed_tsupport _).isOpen_compl.mem_nhds hx)] with q hq
  exact (left_zero (x := q.1) (f := f) hq).symm

theorem pair_integrable (hj : PointSource.Joint ν Y H) (hy : Function.Injective y)
    (hV : ContDiff ℝ ∞ V) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (h₁ : Flat y f)
    (hW : ContDiff ℝ ∞ W) (hg : ContDiff ℝ ∞ g) (hd : HasCompactSupport g) (h₂ : Flat y g)
    (h : Apart f g) :
    Integrable (Function.uncurry (pair H τ l y V f W g)) (volume.prod volume) := by
  refine (pair_continuous hj hy hV hf h₁ hW hg h₂ h).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (hc.isCompact.prod hd.isCompact) ?_)
  intro p hp
  constructor
  · by_contra h
    exact hp (left_zero (fun hh => h (tsupport_fderiv_subset ℝ hh)))
  · by_contra h
    exact hp (right_zero (fun hh => h (tsupport_fderiv_subset ℝ hh)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Repeat
end
