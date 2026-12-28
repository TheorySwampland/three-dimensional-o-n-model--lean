module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Quadrature

/-! Uniform domination and convergence of linear coefficients on
fixed magnetic windows. Only the primitive point readings, with
moving coordinates in the compact product, are prescribed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Quadrature

open Filter MeasureTheory Set
open QFTInfra.Foundation (Point)
open scoped Topology

variable {m : ℕ} {K : Fin m → Set (Point 2)}

def support (K : Fin m → Set (Point 2)) : Set (Position m) := {x | ∀ i, x i ∈ K i}

def Moving (K : Fin m → Set (Point 2)) (F : ℕ → Position m → ℝ) (f : Position m → ℝ) : Prop :=
  ∀ x ∈ support K, Tendsto (fun z : ℕ × Position m => F z.1 z.2)
    (atTop ×ˢ 𝓝[support K] x) (𝓝 (f x))

variable {F : ℕ → Position m → ℝ} {f : Position m → ℝ}

theorem Moving.bounded (h : Moving K F f) (hk : ∀ i, IsCompact (K i)) :
    ∃ C : ℝ, ∀ᶠ n in atTop, ∀ x ∈ support K, |F n x| ≤ C := by
  have hc : IsCompact (support K) := isCompact_pi_infinite hk
  by_contra hn
  have bad (j : ℕ) : ∃ n ≥ j, ∃ x ∈ support K, (j:ℝ) < |F n x| := by
    by_contra! ht
    exact hn ⟨j,eventually_atTop.mpr ⟨j,ht⟩⟩
  choose n hn' x hx he using bad
  have ht : Tendsto n atTop atTop := tendsto_atTop_mono hn' tendsto_id
  obtain ⟨y,hy,φ,hφ,hx'⟩ := hc.tendsto_subseq hx
  have hy' : Tendsto (x ∘ φ) atTop (𝓝[support K] y) :=
    tendsto_nhdsWithin_iff.mpr ⟨hx',Eventually.of_forall fun j => hx (φ j)⟩
  have hl := ((h y hy).comp ((ht.comp hφ.tendsto_atTop).prodMk hy')).abs
  have hu : Tendsto (fun j => (φ j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop
  obtain ⟨j,hj,hj'⟩ := ((hl.eventually_le_const (lt_add_one _)).and
    (hu.eventually_ge_atTop (|f y|+1))).exists
  exact (he (φ j)).not_ge (hj.trans hj')

theorem Moving.integral (h : Moving K F f) (hk : ∀ i, IsCompact (K i))
    (hi : ∀ n, Integrable (F n) (domain K)) :
    Tendsto (fun n => ∫ x, F n x ∂domain K) atTop (𝓝 (∫ x, f x ∂domain K)) := by
  have hf : ∀ i, IsFiniteMeasure (volume.restrict (K i)) := fun i =>
    isFiniteMeasure_restrict.mpr (hk i).measure_lt_top.ne
  have hμ : IsFiniteMeasure (domain K) := by unfold domain; infer_instance
  have ha : ∀ᵐ x ∂domain K, x ∈ support K := by
    refine ae_all_iff.mpr fun i => ?_
    exact (Measure.quasiMeasurePreserving_eval (fun j => volume.restrict (K j)) i).ae
      (ae_restrict_mem (hk i).measurableSet)
  obtain ⟨C,hC⟩ := h.bounded hk
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => C)
    (Eventually.of_forall fun n => (hi n).aestronglyMeasurable) ?_ (integrable_const C) ?_
  · filter_upwards [hC] with n hn
    filter_upwards [ha] with x hx
    rw [Real.norm_eq_abs]
    exact hn x hx
  · filter_upwards [ha] with x hx
    have ht : Tendsto (fun n : ℕ => (n,x)) atTop (atTop ×ˢ 𝓝[support K] x) :=
      tendsto_id.prodMk (tendsto_const_nhdsWithin hx)
    exact (h x hx).comp ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Quadrature
