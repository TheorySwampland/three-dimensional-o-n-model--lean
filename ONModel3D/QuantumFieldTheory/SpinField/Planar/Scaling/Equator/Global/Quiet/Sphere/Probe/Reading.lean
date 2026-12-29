module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Probe.Pair
import Mathlib.Tactic.Ring

/-! Limits of positive spherical windows and their exact Gram form.
The stated bounds permit poles and moving supports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Probe

open Critical Filter MeasureTheory Set Real
open QFTInfra.Foundation (Point)
open scoped Topology InnerProductSpace

variable {μ : FieldLaw 2} {c Δ : ℝ}

structure Approaches (Δ : ℝ) (p : Point 2 → ℝ) (f : ℕ → RealTest) : Prop where
  bounded : ∀ n, Below Δ ⇑(f n)
  tends : ∀ᵐ x, Tendsto (fun n => f n x) atTop (𝓝 (p x))

def Reads (hu : Stress.UnitCovariance (μ.map fun ω => c • ω) Δ) (p : Point 2 → ℝ)
    (X : Lp ℝ 2 μ.toMeasure) : Prop :=
  ∃ f : ℕ → RealTest, Approaches Δ p f ∧ Tendsto (fun n => valued hu (f n)) atTop (𝓝 X)

variable {p q : Point 2 → ℝ} {f g : ℕ → RealTest}
    {hu : Stress.UnitCovariance (μ.map fun ω => c • ω) Δ}
    {X Y : Lp ℝ 2 μ.toMeasure}

theorem Approaches.gram (hf : Approaches Δ p f) (hg : Approaches Δ q g)
    (hu : Stress.UnitCovariance (μ.map fun ω => c • ω) Δ)
    (hΔ : Δ ∈ Ioo (0:ℝ) (3/2)) {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {m n : ι → ℕ} (hm : Tendsto m l atTop) (hn : Tendsto n l atTop) :
    Tendsto (fun i => ⟪valued hu (f (m i)),valued hu (g (n i))⟫_ℝ) l
      (𝓝 (∫ x, product Δ p q x)) := by
  simp only [valued_inner]
  exact product_limit hΔ (fun i => hf.bounded (m i)) (fun i => hg.bounded (n i))
    (hf.tends.mono fun _ h => h.comp hm) (hg.tends.mono fun _ h => h.comp hn)

theorem Approaches.converges (hf : Approaches Δ p f)
    (hu : Stress.UnitCovariance (μ.map fun ω => c • ω) Δ) (hΔ : Δ ∈ Ioo (0:ℝ) (3/2)) :
    Tendsto (fun n => valued hu (f n)) atTop
      (𝓝 (limUnder atTop (fun n => valued hu (f n)))) := by
  apply tendsto_nhds_limUnder
  apply cauchySeq_tendsto_of_complete
  rw [cauchySeq_iff_tendsto_dist_atTop_0,← prod_atTop_atTop_eq]
  have h₁ : Tendsto (Prod.fst : ℕ × ℕ → ℕ) (atTop ×ˢ atTop) atTop := tendsto_fst
  have h₂ : Tendsto (Prod.snd : ℕ × ℕ → ℕ) (atTop ×ˢ atTop) atTop := tendsto_snd
  have ht := ((hf.gram hf hu hΔ h₁ h₁).sub
    ((hf.gram hf hu hΔ h₁ h₂).const_mul 2)).add (hf.gram hf hu hΔ h₂ h₂)
  have hzero (s : ℝ) : s-2*s+s = 0 := by ring
  rw [hzero] at ht
  have hd : Tendsto (fun ij : ℕ × ℕ => dist (valued hu (f ij.1)) (valued hu (f ij.2)) ^ 2)
      (atTop ×ˢ atTop) (𝓝 0) := by
    refine ht.congr fun i => ?_
    rw [dist_eq_norm,norm_sub_sq_real,← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq]
  simpa only [Real.sqrt_zero,Real.sqrt_sq dist_nonneg] using hd.sqrt

theorem Reads.gram (hx : Reads hu p X) (hy : Reads hu q Y) (hΔ : Δ ∈ Ioo (0:ℝ) (3/2)) :
    ⟪X,Y⟫_ℝ = ∫ x, product Δ p q x := by
  obtain ⟨_,hf,ht⟩ := hx
  obtain ⟨_,hg,hu'⟩ := hy
  exact tendsto_nhds_unique (ht.inner (𝕜 := ℝ) hu') (hf.gram hg hu hΔ tendsto_id tendsto_id)

theorem Reads.unique (hx : Reads hu p X) (hy : Reads hu p Y) (hΔ : Δ ∈ Ioo (0:ℝ) (3/2)) :
    X = Y := by
  apply sub_eq_zero.mp
  rw [← norm_eq_zero,← sq_eq_zero_iff,norm_sub_sq_real,← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq,hx.gram hx hΔ,hx.gram hy hΔ,hy.gram hy hΔ]
  ring

theorem Reads.limit (hx : Reads hu p X) (hf : Approaches Δ p f)
    (hΔ : Δ ∈ Ioo (0:ℝ) (3/2)) :
    Tendsto (fun n => valued hu (f n)) atTop (𝓝 X) := by
  rw [hx.unique ⟨f,hf,hf.converges hu hΔ⟩ hΔ]
  exact hf.converges hu hΔ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere.Probe
end
