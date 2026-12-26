module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Rank.Input
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Upper.Pointwise

/-! Linear operations for the joint mean over the coins and spins.
No measurable dependence of spectral bases or partitions is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Range

open Moderate Upper
open Variance (Tame chance)

variable {T : Type} [Fintype T] [DecidableEq T] {N : ℕ+}
  {p : ℝ} {H : (Vertex T → Spin N) → ℝ}

structure Averaged (p : ℝ) (H : (Vertex T → Spin N) → ℝ) (f : Rank.Outcome T N)
    (x : ℝ) : Prop where
  tame : ∀ ω, Tame (f ω)
  eq : chance p H f = x

variable {f g : Rank.Outcome T N} {x y : ℝ}

theorem averaged (p : ℝ) (H : (Vertex T → Spin N) → ℝ)
    (hf : ∀ ω, Tame (f ω)) : Averaged p H f (chance p H f) :=
  ⟨hf, rfl⟩

theorem Averaged.const (p : ℝ) (hH : Continuous H) (c : ℝ) :
    Averaged p H (fun _ _ => c) c :=
  ⟨fun _ => Variance.tame_const _, Variance.chance_const
    (fun _ => rfl) (LayerBridge.Capacity.mean_const hH c)⟩

theorem Averaged.add (hf : Averaged p H f x) (hg : Averaged p H g y) (hH : Continuous H) :
    Averaged p H (fun ω σ => f ω σ + g ω σ) (x + y) :=
  ⟨fun ω => (hf.tame ω).add (hg.tame ω), by
    rw [Variance.chance_add hH hf.tame hg.tame, hf.eq, hg.eq]⟩

theorem Averaged.scale (hf : Averaged p H f x) (r : ℝ) :
    Averaged p H (fun ω σ => r * f ω σ) (r * x) :=
  ⟨fun ω => (hf.tame ω).const_mul r, by rw [Variance.chance_const_mul, hf.eq]⟩

theorem Averaged.div (hf : Averaged p H f x) (r : ℝ) :
    Averaged p H (fun ω σ => f ω σ / r) (x / r) := by
  simpa only [div_eq_inv_mul] using hf.scale r⁻¹

theorem Averaged.mono (hg : Averaged p H g y) (hp : 0 ≤ p) (hp₁ : p ≤ 1)
    (hH : Continuous H) (hf : ∀ ω, Tame (f ω)) (he : ∀ ω σ, f ω σ ≤ g ω σ) :
    chance p H f ≤ y := (Variance.chance_mono hp hp₁ hH hf hg.tame he).trans_eq hg.eq

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Range
end
