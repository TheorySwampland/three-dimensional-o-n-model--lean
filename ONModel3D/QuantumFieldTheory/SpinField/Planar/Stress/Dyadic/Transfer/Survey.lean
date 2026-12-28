module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Change
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Speed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Exchange

/-! Use the large and punctured tables of a single insertion. All
positions are expressed relative to the inserted mark in its own
mesh units. The speed cost has degree four in the cutoff depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

variable (N : Nets) (W : Grid.Window) {ν : Grid.Law} {ω : Sample} {k : Label}
    {p : Part} {r : ℕ} {R E F L : ℝ}

/-- The weighted variation of the old rows when inserting the marked point. -/
def affineChange (ν : Grid.Law) (r : ℕ) (p : Part) (ω : Sample) (k : Label) : ℝ :=
  let T := N.largeTable W ν r ω k
  let U := N.patchTable W ν r ω k
  Chain.Table.affineCost U.pos (polarization p)
    (Chain.Table.changeDistance ν r (N.insertEquiv ω k) T.signal T.velocity U.signal U.velocity)

def speedPrice (k : ℕ) (W : Grid.Window) :=
  9 * (capacity k * 5 ^ 3) * 500 * (8 * budget k W)

theorem speedPrice_pos (k : ℕ) : 0 < speedPrice k W := by
  have := capacity_pos k
  have hb := zero_lt_one.trans_le (budget_one W k)
  unfold speedPrice
  positivity

theorem survey_pos (ν : Grid.Law) (r : ℕ) {S : Finset Label}
    (hs : S ⊆ insert k (N.patch ω k)) (j i : ↥S) :
    ‖(N.survey W ν r ω k S j).pos i‖ ≤ 500 * N.depth k.1 :=
  (Scaling.Collision.norm_le_radius _).trans
    (N.survey_radius W ν r (hs.trans (N.patch_subset ω k)) j i)

theorem speed_bound (hν : IsFreeBoundaryState betaChi ν) (hc : N.Comparable)
    (r : ℕ) (p : Part) (ω : Sample) (k : Label) :
    let T := N.largeTable W ν r ω k
    let U := N.patchTable W ν r ω k
    Chain.Table.affineCost U.pos (polarization p)
      (Chain.Table.speedCost ν (N.insertEquiv ω k) T.velocity U.velocity) ≤
        speedPrice N.k W * N.depth k.1 ^ 4 := by
  let T := N.largeTable W ν r ω k
  let U := N.patchTable W ν r ω k
  have h₀ := zero_le_one.trans (N.depth_one k.1)
  have hb := zero_le_one.trans (budget_one W N.k)
  have hs : N.patch ω k ⊆ insert k (N.patch ω k) := Finset.subset_insert _ _
  have hv := (N.survey_regular W hν hc r ω k _ T.root).velocity
  have hw := (N.survey_regular W hν hc r ω k _ U.root).velocity
  have h := Chain.Table.affineSpeed (N.insertEquiv ω k) p
    (N.survey_pos W ν r hs U.root) hb hv hw
  have hh := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        ((Grid.card_le_dimension _).trans (N.patch_dimension hc hs)) (by norm_num : (0:ℝ) ≤ 9))
        (by positivity : 0 ≤ 500 * N.depth k.1))
      (by positivity : 0 ≤ 8 * budget N.k W)
  refine h.trans (hh.trans_eq ?_)
  unfold speedPrice
  ring

theorem changes_integrable (hν : IsFreeBoundaryState betaChi ν) (hc : N.Comparable)
    (hr : 2 * N.reach ≤ r) (p : Part) (b : Bool) (ω : Sample) :
    Integrable (total r (N.changes W ν p b ω)) ν.toMeasure :=
  integrable_finsetSum' _ fun u _ =>
    (N.changes_estimate W hν hc p b hr (fun t => N.depth_le hc t b) ω u).integrable

/-- The exchange cost is incurred once for each sign, and the wall test
is applied only after summing over all displacement labels. -/
theorem wall_exchange (hν : IsFreeBoundaryState betaChi ν) (hc : N.Comparable)
    (hr : 2 * N.reach ≤ r) (p : Part) (ω : Sample) (k : Label)
    (hx : (∫ σ, |total r (N.changes W ν p k.1 ω) σ -
      (Grid.centered ν (Chain.fullRead (N.largeTable W ν r ω k) ν (N.depth k.1) p) σ -
       Grid.centered ν (Chain.fullRead (N.patchTable W ν r ω k) ν (N.depth k.1) p) σ)|
        ∂ν.toMeasure) ≤ R)
    (he : Chain.Residual (N.largeTable W ν r ω k) ν (N.depth k.1) p E)
    (hf : Chain.Residual (N.patchTable W ν r ω k) ν (N.depth k.1) p F) (hL : 0 < L) :
    wallReading ν (total r (N.changes W ν p k.1 ω)) r ≤
      R + (2 * E + 2 * F) + (L * N.affineChange W ν r p ω k +
        speedPrice N.k W * N.depth k.1 ^ 4 / L) := by
  let T := N.largeTable W ν r ω k
  let U := N.patchTable W ν r ω k
  obtain ⟨hS, hV, hs⟩ := N.survey_bound W hν hc r ω k _ T.root
  obtain ⟨hT, hU, ht⟩ := N.survey_bound W hν hc r ω k _ U.root
  have hu := Chain.exchange (T := T) (U := U) (N.insertEquiv ω k) hν (N.depth_one k.1)
    (N.mark_zero W ν r ω k) (N.patch_pos W ν r ω k)
    hS hV hT hU hs ht (N.changes_integrable W hν hc hr p k.1 ω) hx he hf hL
  exact hu.trans (add_le_add le_rfl (add_le_add le_rfl
    (div_le_div_of_nonneg_right (N.speed_bound W hν hc r p ω k) hL.le)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets
end
