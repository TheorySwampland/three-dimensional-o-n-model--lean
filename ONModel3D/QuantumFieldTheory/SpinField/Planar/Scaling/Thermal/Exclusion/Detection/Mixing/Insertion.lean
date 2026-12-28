module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Wall

/-! Inserting a positive test into either preparation gives a
dominated wall reading. The two ratios below use disjoint finite
walls, even when the corresponding sources have much larger support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing

open Filter MeasureTheory StatisticalMechanics PhaseDiagram CenterPlane
open NonGaussian (betaChi)
open Wall (Observable Pair rim vacuum)

def left (p : Pair) (f : Observable) (hf : Test (p.A : Set Site) f) : Pair :=
  { p with
    X := p.X * f
    near := fun _ _ he => congrArg₂ (· * ·) (p.near he) (hf.depends he)
    near_nonneg := fun σ => mul_nonneg (p.near_nonneg σ) (hf.mem σ).1 }

def right (p : Pair) (g : Observable) (hg : Test (p.D : Set Site)ᶜ g) : Pair :=
  { p with
    Y := p.Y * g
    far := fun _ _ he => congrArg₂ (· * ·) (p.far he) (hg.depends he)
    far_nonneg := fun σ => mul_nonneg (p.far_nonneg σ) (hg.mem σ).1 }

theorem left_le (p : Pair) (f : Observable) (hf : Test (p.A : Set Site) f)
    (σ : SpinConfiguration 2) : (left p f hf).front σ ≤ p.front σ := by
  change resample betaChi p.A (p.X * f) σ ≤ resample betaChi p.A p.X σ
  rw [← integral_updateLaw, ← integral_updateLaw]
  exact integral_mono
    ((p.X * f).continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
    (p.X.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
    (fun τ => mul_le_of_le_one_right (p.near_nonneg τ) (hf.mem τ).2)

theorem left_ratio (p : Pair) (f : Observable) (hf : Test (p.A : Set Site) f) :
    ∃ a, Test (rim p.A : Set Site) a ∧
      ∀ᵐ σ ∂vacuum, (left p f hf).front σ = p.front σ * a σ := by
  let q := left p f hf
  exact Test.ratio q.front.continuous.measurable p.front.continuous.measurable
    q.front_depends p.front_depends q.front_nonneg (.of_forall (left_le p f hf))

theorem right_ratio (p : Pair) (g : Observable) (hg : Test (p.D : Set Site)ᶜ g) :
    ∃ b, Test (rim p.D : Set Site) b ∧
      ∀ᵐ σ ∂vacuum, (right p g hg).back σ = p.back σ * b σ := by
  let q := right p g hg
  refine Test.ratio q.back_measurable p.back_measurable
    q.back_depends p.back_depends q.back_nonneg ?_
  have he : ⇑q.Y ≤ᵐ[vacuum] ⇑p.Y :=
    .of_forall fun τ => mul_le_of_le_one_right (p.far_nonneg τ) (hg.mem τ).2
  have h := condExp_mono (m := observed 2 (rim p.D : Set Site))
    (Wall.integrable q.Y) (Wall.integrable p.Y) he
  filter_upwards [q.back_eq,p.back_eq,h] with σ ha hb hc
  exact (ha.trans_le hc).trans_eq hb.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing
