module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Groups.Scalar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Transport.Space

/-! The strong square convergence of scalar readings is equivalent to Hilbert convergence on
the coupling. Linear operations therefore preserve the represented magnetic limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Scalar

open Critical Filter MeasureTheory
open Plane.Bridge (Config)
open Recovery.Plane.Transport (embed embedded)
open Recovery.Separation.Transfer (Square)
open scoped Topology RealInnerProductSpace

variable {Ξ ι : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ}
    {μ : FieldLaw 2} {ν : Measure Config} {π : ℕ → Ξ → Config} {g : Ξ → Field 2}
    {j : ι → ℕ} {V : Ultrafilter ι} {f F : ι → Config → ℝ}

theorem dist_sq {u v : Lp ℝ 2 ρ} {P Q : Ξ → ℝ}
    (hu : ⇑u =ᵐ[ρ] P) (hv : ⇑v =ᵐ[ρ] Q) :
    dist u v ^ 2 = ∫ ξ, (P ξ - Q ξ)^2 ∂ρ := by
  rw [dist_eq_norm,← real_inner_self_eq_norm_sq,L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub u v,hu,hv] with ξ he h₁ h₂
  simp only [he,Pi.sub_apply,h₁,h₂,Real.inner_apply,sq]

theorem iff_tendsto (hg : MeasurePreserving g ρ μ.toMeasure) {q : ι → Lp ℝ 2 ρ}
    (hq : ∀ p, ⇑(q p) =ᵐ[ρ] f p ∘ π (j p)) :
    Scalar ρ μ π g j V f ↔ ∃ x : Lp ℝ 2 μ.toMeasure, Tendsto q V (𝓝 (embed hg x)) := by
  unfold Scalar
  apply exists_congr
  intro x
  have he (p : ι) : dist (q p) (embed hg x) ^ 2 =
      ∫ ξ, (f p (π (j p) ξ) - x (g ξ))^2 ∂ρ :=
    dist_sq (hq p) (Lp.coeFn_compMeasurePreserving x hg)
  constructor
  · intro h
    refine tendsto_iff_dist_tendsto_zero.mpr ?_
    have H := h.congr fun p => (he p).symm
    simpa only [Real.sqrt_zero,Real.sqrt_sq dist_nonneg] using H.sqrt
  · intro h
    have H := tendsto_iff_dist_tendsto_zero.mp h
    simpa only [he,zero_pow (by decide : 2 ≠ 0)] using H.pow 2

def lift (hπ : ∀ n, MeasurePreserving (π n) ρ ν) (j : ι → ℕ)
    (h : ∀ p, MemLp (f p) 2 ν) (p : ι) : Lp ℝ 2 ρ :=
  embed (hπ (j p)) ((h p).toLp (f p))

theorem lift_ae (hπ : ∀ n, MeasurePreserving (π n) ρ ν) (j : ι → ℕ)
    (h : ∀ p, MemLp (f p) 2 ν) (p : ι) : ⇑(lift hπ j h p) =ᵐ[ρ] f p ∘ π (j p) :=
  embedded (hπ (j p)) (h p).coeFn_toLp

theorem iff_lift (hπ : ∀ n, MeasurePreserving (π n) ρ ν)
    (hg : MeasurePreserving g ρ μ.toMeasure) (h : ∀ p, MemLp (f p) 2 ν) :
    Scalar ρ μ π g j V f ↔ ∃ x : Lp ℝ 2 μ.toMeasure, Tendsto (lift hπ j h) V (𝓝 (embed hg x)) :=
  iff_tendsto hg (lift_ae hπ j h)

theorem congr (h : Scalar ρ μ π g j V f) (hπ : ∀ n, MeasurePreserving (π n) ρ ν)
    (he : ∀ᶠ p in V, f p =ᵐ[ν] F p) : Scalar ρ μ π g j V F := by
  obtain ⟨x,hx⟩ := h
  refine ⟨x,hx.congr' ?_⟩
  filter_upwards [he] with p hp
  refine integral_congr_ae ?_
  filter_upwards [(hπ (j p)).quasiMeasurePreserving.ae_eq_comp hp] with ξ hξ
  change f p (π (j p) ξ) = F p (π (j p) ξ) at hξ
  exact congrArg (fun b => (b - x (g ξ))^2) hξ

theorem of_square (hg : MeasurePreserving g ρ μ.toMeasure) (hj : Tendsto j V atTop)
    {b : ℕ → Config → ℝ} {u : Field 2 → ℝ} (hu : MemLp u 2 μ.toMeasure)
    (h : Square ρ (fun n => b n ∘ π n) (u ∘ g)) :
    Scalar ρ μ π g j V (fun p => b (j p)) := by
  refine ⟨hu.toLp u,(h.limit.comp hj).congr fun p => ?_⟩
  refine integral_congr_ae ?_
  filter_upwards [hg.quasiMeasurePreserving.ae_eq_comp hu.coeFn_toLp] with ξ hξ
  change (hu.toLp u) (g ξ) = u (g ξ) at hξ
  exact congrArg (fun b₀ => (b (j p) (π (j p) ξ) - b₀)^2) hξ.symm

theorem const (hg : MeasurePreserving g ρ μ.toMeasure) (c : ℝ) :
    Scalar ρ μ π g j V (fun _ _ => c) := by
  let hc : MemLp (fun _ : Field 2 => c) 2 μ.toMeasure := memLp_const _
  refine ⟨hc.toLp _,tendsto_const_nhds.congr fun p => ?_⟩
  rw [← integral_zero (μ := ρ) (G := ℝ)]
  apply integral_congr_ae
  filter_upwards [hg.quasiMeasurePreserving.ae_eq_comp hc.coeFn_toLp] with ξ hξ
  change (hc.toLp fun _ => c) (g ξ) = c at hξ
  simp only [hξ,sub_self,zero_pow (by decide : 2 ≠ 0)]

theorem add (hf : Scalar ρ μ π g j V f) (hF : Scalar ρ μ π g j V F)
    (hπ : ∀ n, MeasurePreserving (π n) ρ ν) (hg : MeasurePreserving g ρ μ.toMeasure)
    (hm : ∀ p, MemLp (f p) 2 ν) (hM : ∀ p, MemLp (F p) 2 ν) :
    Scalar ρ μ π g j V (fun p σ => f p σ + F p σ) := by
  obtain ⟨x,hx⟩ := (iff_lift hπ hg hm).mp hf
  obtain ⟨y,hy⟩ := (iff_lift hπ hg hM).mp hF
  have hq (p : ι) : ⇑(lift hπ j hm p + lift hπ j hM p) =ᵐ[ρ]
      (fun σ => f p σ + F p σ) ∘ π (j p) :=
    (Lp.coeFn_add _ _).trans ((lift_ae hπ j hm p).add (lift_ae hπ j hM p))
  exact (iff_tendsto hg hq).mpr ⟨x+y,by rw [map_add]; exact hx.add hy⟩

theorem smul (hf : Scalar ρ μ π g j V f) (hπ : ∀ n, MeasurePreserving (π n) ρ ν)
    (hg : MeasurePreserving g ρ μ.toMeasure) (hm : ∀ p, MemLp (f p) 2 ν) (c : ℝ) :
    Scalar ρ μ π g j V (fun p σ => c * f p σ) := by
  obtain ⟨x,hx⟩ := (iff_lift hπ hg hm).mp hf
  have hq (p : ι) : ⇑(c • lift hπ j hm p) =ᵐ[ρ] (fun σ => c * f p σ) ∘ π (j p) :=
    (Lp.coeFn_smul _ _).trans ((EventuallyEq.rfl : (fun _ : Ξ => c) =ᵐ[ρ] fun _ => c).mul
      (lift_ae hπ j hm p))
  exact (iff_tendsto hg hq).mpr ⟨c • x,by rw [map_smul]; exact hx.const_smul c⟩

theorem sum {I : Type*} (s : Finset I) {b : I → ι → Config → ℝ}
    (hπ : ∀ n, MeasurePreserving (π n) ρ ν) (hg : MeasurePreserving g ρ μ.toMeasure)
    (hb : ∀ i ∈ s, Scalar ρ μ π g j V (b i)) (hm : ∀ i ∈ s, ∀ p, MemLp (b i p) 2 ν) :
    Scalar ρ μ π g j V (fun p σ => ∑ i ∈ s, b i p σ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (const (j := j) (V := V) (π := π) hg 0)
  | insert i s hi ih =>
    have hsi := ih (fun k hk => hb k (Finset.mem_insert_of_mem hk))
      (fun k hk => hm k (Finset.mem_insert_of_mem hk))
    have h := (hb i (Finset.mem_insert_self _ _)).add hsi hπ hg (hm i (Finset.mem_insert_self _ _))
      (fun p => memLp_finsetSum _ fun k hk => hm k (Finset.mem_insert_of_mem hk) p)
    simpa only [Finset.sum_insert hi] using h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Scalar
end
