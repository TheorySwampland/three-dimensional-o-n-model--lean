module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Erase.Reader
import Mathlib.Tactic.Positivity

/-! Uniform costs of the two errors. Only the discretization
error depends on the number of children. Thus the erasure rate can
be selected before the transition width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Erase

open MeasureTheory StatisticalMechanics NonGaussian Finset
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Band.Tree (child combine)
open Recovery.Layer.Match.Stair (Region multiplier)
open Recovery.Letter
open Piece (Row Heights slope slope_pos read continuous_read)
open Quantize (Plan)
open Lookup.Single (Near)
open UniqueCFT.Report (Law)
open Cell (Aligned)
open Degrade (span)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {q r n k l : ℕ} {Δ m δ ξ : ℝ} {H : Type} [Fintype H] [MeasurableSpace H]
    [MeasurableSingletonClass H] (T : Plan H (volume : Measure (Heights q)))
    {ν π : ProbabilityMeasure Ω} {i : Site} (e : Tag.Gain) (hΔ : Δ < 3/4) (u : Tag.Gain)

def volumeCost (q r n : ℕ) :=
  1 + ((box n).card:ℝ) * Fintype.card (Row q r × Fin 2)

theorem size_bound (hν : IsFreeBoundaryState betaChi ν) (hπ : Region π 0 (combine n l) i)
    (q r : ℕ) :
    Integrable (size ν q r n l i) π.toMeasure ∧
      (∫ σ, size ν q r n l i σ ∂π.toMeasure) ≤ volumeCost q r n := by
  have hi (d : ↥(box n)) (_ : d ∈ univ) :=
    ((continuous_read ν 0 l q r (child n i d)).norm.integrable_of_hasCompactSupport
      (μ := π.toMeasure) (.of_compactSpace _))
  have ht := integrable_finsetSum _ hi
  refine ⟨(integrable_const (1:ℝ)).add ht,?_⟩
  unfold size volumeCost
  rw [integral_add (integrable_const _) ht,integral_const,probReal_univ,one_smul,
    integral_finsetSum _ hi]
  refine add_le_add le_rfl ((sum_le_card_nsmul _ _ _ fun d _ =>
    Draw.read_moment hν (Draw.child_region hπ d) q r).trans_eq ?_)
  rw [card_univ,Fintype.card_coe,nsmul_eq_mul]

theorem signal_bound (hν : IsFreeBoundaryState betaChi ν)
    (hπ : Region π 0 (combine n l) i) (q r : ℕ)
    (hz : |multiplier ν n l ((width n:ℝ)^Δ)-1| ≤ ξ) (hξ : ξ ≤ 1) :
    let f (σ : Ω) := (coins e ↥(box n)).mean (fun a => difference ν q r n l i Δ a σ)
    Integrable f π.toMeasure ∧ (∫ σ, f σ ∂π.toMeasure) ≤
      (ξ + 2 * Real.sqrt e.val) * Fintype.card (Row q r × Fin 2) := by
  let p := coins e ↥(box n)
  let z := multiplier ν n l ((width n:ℝ)^Δ)
  have hz' : |z| ≤ 2 := by
    change |z-1| ≤ ξ at hz
    have := abs_le.mp hz
    rw [abs_le]
    constructor <;> linarith only [this.1,this.2,hξ]
  have hi (a : Word Bool n) (_ : a ∈ univ) :=
    (((continuous_const (y := z)).smul ((continuous_read ν 0 (combine n l) q r i).sub
      (continuous_missing (location l n) q r ν (combine n l) i a))).sub
        (continuous_read ν 0 (combine n l) q r i)).norm.integrable_of_hasCompactSupport
        (μ := π.toMeasure) (.of_compactSpace _) |>.const_mul (p.mass a)
  refine ⟨integrable_finsetSum _ hi,?_⟩
  refine Eq.trans_le ?_ (partial_cost e (location l n) q r hν hπ hz hz')
  exact (integral_finsetSum _ hi).trans (sum_congr rfl fun a _ => integral_const_mul _ _)

def price (q r k : ℕ) (m δ ξ : ℝ) := δ * 100^(k+1) * volumeCost q r (span 1 k) +
  slope q r m * ((ξ + 2 * Real.sqrt e.val) * Fintype.card (Row q r × Fin 2))

theorem near (hν : IsFreeBoundaryState betaChi ν) (hm : 0 < m) (hu : u.val ≤ δ)
    (hp : Degrade.Accurate T r m δ) (h : Aligned q r l)
    (hz : |multiplier ν (span 1 k) l ((width (span 1 k):ℝ)^Δ)-1| ≤ ξ) (hξ : ξ ≤ 1) :
    Near (price e q r k m δ ξ) (layer T e hΔ u ν l r k m)
      (Draw.grid T ν 0 (combine (span 1 k) l) r m) := by
  intro π i hi
  obtain ⟨hs,hb⟩ := size_bound hν hi q r
  obtain ⟨hf,hg⟩ := signal_bound e hν hi q r hz hξ
  have h₁ := hs.const_mul (δ * 100^(k+1))
  have h₂ := hf.const_mul (slope q r m)
  refine (integral_mono_of_nonneg
    (.of_forall fun _ => sum_nonneg fun _ _ => abs_nonneg _) (h₁.add h₂)
    (.of_forall (layer_error T e hΔ u hν hm hu hp h i))).trans ?_
  rw [integral_add' h₁ h₂,integral_const_mul,integral_const_mul]
  have hδ := u.pos.trans_le hu
  exact add_le_add (mul_le_mul_of_nonneg_left hb (by positivity))
    (mul_le_mul_of_nonneg_left hg (slope_pos _ _ hm).le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Erase
end
