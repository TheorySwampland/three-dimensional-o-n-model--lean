module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Cost.Block
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Cost.Cut

/-! A common deletion estimate for all cells in both subpanels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse.Cost

open MeasureTheory Filter ProbabilityTheory StatisticalMechanics StatisticalMechanics.FixedCenter.Five
open StatisticalMechanics.LayerBridge.Capacity (splice)
open NonGaussian.Bridge.Prediction (coord continuous_splice coord_cont)
open Scaling.Equator.Window.Bridge
open Posterior.Precision

open NonGaussian (betaChi boxSum)
open Block (width center)
open Height.Distance (Profile)

variable {ν : Grid.Law} {M ε : ℝ}

/-- The two subpanels need only be disjoint subsets of the chosen labels. -/
def RowBound (ν : Grid.Law) (M ε u : ℝ) (L : ℕ) : Prop :=
  ∀ {I : Type} [Fintype I] {N : Nets} {r : ℕ} {ω : Nets.Sample} {b : Bool}
    {j : I → Nets.Label} {A B D : Finset I} {c v : Site} {J : Finset Site},
    Block.Panel N r ω b j D c L v → J ∈ Block.pinsets v → A ⊆ D → B ⊆ D → Disjoint A B →
    Fine N (u * width L) → ∀ z : Profile,
    (∀ i ∈ D, Block.precision N ν ω b z (j i) ≤ M / boxSum ν (width L)) →
    bill (Block.law (center c L v) (5 * width L)) (Block.region c L J)
      (position N r ω j A B) (amplitude N r ω j A B ν b z)
      (mask N r ω j A B (Block.region c L J) (u * width L)) ≤ ε

theorem row_bill (hν : IsFreeBoundaryState betaChi ν) (hu : Envelope ν M)
    (hm : 0 < M) (he : 0 < ε) :
    ∃ u : ℝ, 0 < u ∧ u ≤ 1 ∧ ∀ᶠ L : ℕ in atTop,
      4 ≤ u * (width L : ℝ) ∧ RowBound ν M ε u L := by
  obtain ⟨u,hu',hh⟩ := block_bill hν hu hm he
  let t := min 1 u
  have ht : 0 < t := lt_min one_pos hu'
  have ht' : Tendsto (fun L => t * (width L : ℝ)) atTop atTop := by
    refine Tendsto.const_mul_atTop ht (tendsto_natCast_atTop_atTop.comp ?_)
    exact tendsto_atTop_mono (f := fun L : ℕ => L) (fun L => by unfold width; omega) tendsto_id
  refine ⟨t,ht,min_le_left ..,?_⟩
  filter_upwards [hh, ht'.eventually (eventually_ge_atTop 4)] with L hL hd
  refine ⟨hd,?_⟩
  intro I _ N r ω b j A B D c v J hp hJ ha hb hd' hf z hq
  have hx := position_inside hp ha hb
  refine hL c v J hJ _ _ _ hx (twice ha hb hd' hp.distinct)
    (amplitude_nonneg N r ω j A B ν b z) ?_ ?_
  · intro k
    rw [amplitude_eq]
    have hv := hq _ (label_mem ha hb k)
    by_cases h : 0 ≤ Block.precision N ν ω b z (j (label N r ω j A B k))
    · rw [Real.sq_sqrt h]
      exact hv
    rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge h), zero_pow (by decide : 2 ≠ 0)]
    exact div_nonneg hm.le (NonGaussian.Threshold.boxSum_pos hν _).le
  intro k l _ h
  have htu : t * (width L : ℝ) ≤ u * width L := mul_le_mul_of_nonneg_right
    (min_le_right ..) (by positivity)
  rcases mask_near (S := Block.region c L J) hf (by linarith only [hd]) k l h with ⟨x,hx',he'⟩ | he'
  · exact .inl ⟨x,hx',he'.trans (by linarith only [htu])⟩
  exact .inr (he'.trans (by linarith only [htu]))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse.Cost
end
