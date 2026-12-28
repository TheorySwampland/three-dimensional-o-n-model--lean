module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Place.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Place.Turn

/-! Apply the restored comparisons at every good center. Both the
finite free law and the lattice law now have an error depending only on
the level, independently of the realized sites and the panel height. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid

open Finset StatisticalMechanics Scale
open NonGaussian (betaChi)
open Shell.Fisher (factor factor_pos)

variable {ν μ : State} {R : ℕ} {N X Z U₀ B E C γ : ℝ} {U V W J P Λ : Finset Site}
    {Y₀ : Panel} (t : Grid ν R N)

private theorem inductive_of_restored (a : Bridge.Calibration ν E C γ) (p : t.Prepared U₀ B)
    (hs : step t.J ≤ margin t.α / 16384) (hc : 500 * U₀ * factor E C γ * t.C ≤ B)
    (hμ : ResamplesWindow betaChi V μ) (hp : Disjoint P W)
    (h : ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ q : t.Visit U, q.Restored μ X V J P Y₀ (t.panel W s)
      (B/N^9 + B * whiteCost ν R t.r N t.α (step t.J) 1024 (t.height q.i))) :
    t.Inductive U W μ X V P (truth J ∪ Y₀.read) B := by
  have hB : 0 ≤ B := by
    have := p.nonneg
    have := t.resolution.growth.constant_pos
    have := factor_pos a
    refine le_trans ?_ hc
    positivity
  let e := fun i => B/N^9 + B * whiteCost ν R t.r N t.α (step t.J) 1024 (t.height i)
  refine t.inductive_of_local hμ hp hB (fun s hu =>
    ⟨e,fun i _ => ?_,t.local_of_visit hs p.room (h s hu),fun _ _ => le_rfl⟩)
  have := t.size.base
  have := t.whiteCost_nonneg 1024 i
  unfold e
  positivity

theorem inductive_full (a : Bridge.Calibration ν E C γ) (p : t.Prepared U₀ B)
    (hs : step t.J ≤ margin t.α / 16384) (hc : 500 * U₀ * factor E C γ * t.C ≤ B)
    (hp : Disjoint P W) (hw : W ⊆ V) (hx : 0 < X) (hz : 0 ≤ Z)
    (hprice : 2*Z/X ≤ U₀ * whitePrice ν t.α R t.r)
    (h₀ : Y₀.Fits V Z) (hy : ∀ s ∈ Set.Icc (0:ℝ) 1, (t.panel W s).Fits W Z)
    (h : ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ q : t.Visit U,
      q.Withheld W ν X V J P Y₀ (t.panel W s) B) :
    t.Inductive U W ν X V P (truth J ∪ Y₀.read) B :=
  t.inductive_of_restored a p hs hc (resamplesWindow_of_gibbs (free_isGibbs a.free) V) hp
    fun s hu q => (h s hu q).full a p hc hw hx hz hprice h₀ (hy s hu)

theorem inductive_finite (a : Bridge.Calibration ν E C γ) (σ : SpinConfiguration 2)
    (p : t.Prepared U₀ B) (hs : step t.J ≤ margin t.α / 16384)
    (hc : 500 * U₀ * factor E C γ * t.C ≤ B)
    (hμ : ResamplesWindow betaChi V (volumeLaw betaChi Λ 0 σ)) (hΛ : V ⊆ Λ)
    (hp : Disjoint P W) (hw : W ⊆ V) (hx : 0 < X) (hz : 0 ≤ Z)
    (hprice : 2*Z/X ≤ U₀ * whitePrice ν t.α R t.r)
    (h₀ : Y₀.Fits V Z) (hy : ∀ s ∈ Set.Icc (0:ℝ) 1, (t.panel W s).Fits W Z)
    (h : ∀ s ∈ Set.Icc (0:ℝ) 1, ∀ q : t.Visit U,
      q.Withheld W (volumeLaw betaChi Λ 0 σ) X V J P Y₀ (t.panel W s) B) :
    t.Inductive U W (volumeLaw betaChi Λ 0 σ) X V P (truth J ∪ Y₀.read) B :=
  t.inductive_of_restored a p hs hc hμ hp fun s hu q =>
    (h s hu q).finite a p hc hμ hΛ hw hx hz hprice h₀ (hy s hu)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid
