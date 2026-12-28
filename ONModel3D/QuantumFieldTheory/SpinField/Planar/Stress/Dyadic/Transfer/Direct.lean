module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.HeightChange
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Schedule

/-! A direct variation input for the complete layer.
The averaged signed error retains the cancellation between both
sides of the insertion. The split term is the local truncation cost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

variable (N : Nets) (W : Grid.Window) {ν : Grid.Law} {r : ℕ}
    {a D q M : ℝ}

/-- The three input bounds at the common height-averaged scale. -/
def MeanInsertion (ν : Grid.Law) (r : ℕ) (d : ℝ) : Prop :=
  ∀ (p : Part) (ω : Sample) (k : Label), N.anchor ω k = 0 →
    (∫ η, N.affineChange W ν r p (replaceHeight (!k.1) ω η) k ∂Height.law.toMeasure) ≤
      leverPrice N.k * N.depth k.1 ^ 4 * d ∧
    (∫ η, N.splitCost W ν p r (replaceHeight (!k.1) ω η) k ∂Height.law.toMeasure) ≤ d ∧
    N.HeightChange W ν p r ω k d

theorem wallSmall_of_mean (hν : IsFreeBoundaryState betaChi ν) (hc : N.Comparable)
    (he : Function.Even W.value) (hr : 6 * N.reach ≤ r) (hr' : 0 < r)
    (hm : 1 ≤ M) (hmax : ∀ b, N.depth b ≤ 4 * M)
    (ha : 0 ≤ a) (hD : 0 ≤ D) (hq : 0 ≤ q)
    (hh : N.MeanInsertion W ν r (D * M ^ q * Real.exp (-(a * M)))) :
    N.WallSmall W ν r (a / 2) (gainPrice N.k W D) (q + 4) M := by
  intro p b
  refine N.wall_average W hν hc (by omega) hr' he p b
    (N.preserving_replaceHeight b (!b)) ?_
  intro ω i hi
  obtain ⟨hb, hu, hv⟩ := hh p ω (b,i) hi
  exact (N.signed_height_of_mean W hν hc p hr hi hb
    (N.integrable_splitCost W hν hc p r ω (b,i) (!b)) hu hv
    (Real.exp_pos (a / 2 * M))).trans
      (gain_bound N.k W hm ha hD hq (zero_le_one.trans (N.depth_one b)) (hmax b))

section Pair

variable {L : ℕ} {R : ℝ} {ω : Sample} {k : Label}

/-- Only the two surveys actually used by the marked insertion. -/
def CentralPair (ν : Grid.Law) (r L : ℕ) (ω : Sample) (k : Label) : Prop :=
  Chain.Central (N.surveyAcceleration W ν r ω k (N.enlarged ω k)
    (N.largeTable W ν r ω k).root) ν L ∧
  Chain.Central (N.surveyAcceleration W ν r ω k (N.patch ω k)
    (N.patchTable W ν r ω k).root) ν L

theorem patch_card_le (hc : N.Comparable) {S : Finset Label} (hS : S ⊆ N.enlarged ω k)
    (hm : patchCapacity N.k * N.depth k.1 ^ 3 ≤ (L : ℝ)) :
    (Fintype.card (↥S × Fin 2) : ℝ) ≤ (L : ℝ) :=
  (le_add_of_nonneg_left zero_le_one).trans ((N.patch_dimension hc hS).trans hm)

theorem motion_pair (hν : IsFreeBoundaryState betaChi ν) (hc : N.Comparable)
    (p : Part) (h : Chain.Report.Schedule ν W N.k R D L) (hp : PriceAt N.k W L)
    (hd : N.depth k.1 ≤ Real.exp (L : ℝ))
    (hm : patchCapacity N.k * N.depth k.1 ^ 3 ≤ (L : ℝ))
    (h₀ : N.CentralPair W ν r L ω k) :
    Chain.MotionBound (N.largeTable W ν r ω k) ν p (Real.exp (-(L : ℝ))) ∧
      Chain.MotionBound (N.patchTable W ν r ω k) ν p (Real.exp (-(L : ℝ))) := by
  have hi : N.enlarged ω k ⊆ N.enlarged ω k := Finset.Subset.refl _
  have hj : N.patch ω k ⊆ N.enlarged ω k := Finset.subset_insert _ _
  exact ⟨N.survey_motion W hν hc hi _ p h hp hd (N.patch_card_le hc hi hm) h₀.1,
    N.survey_motion W hν hc hj _ p h hp hd (N.patch_card_le hc hj hm) h₀.2⟩

theorem pair_height (hν : IsFreeBoundaryState betaChi ν) (hc : N.Comparable)
    (p : Part) (h : Chain.Report.Schedule ν W N.k R D L) (hp : PriceAt N.k W L)
    (hd : N.depth k.1 ≤ Real.exp (L : ℝ))
    (hm : patchCapacity N.k * N.depth k.1 ^ 3 ≤ (L : ℝ))
    (ha : N.anchor ω k = 0)
    (h₀ : ∀ z, N.anchor z k = 0 → N.CentralPair W ν r L z k)
    {E : ℝ} (hl : N.MeanLong W ν r ω k E) :
    N.HeightChange W ν p r ω k (2 * Real.exp (-(L : ℝ)) +
      correctionPrice N.k W * N.depth k.1 ^ 33 * Real.sqrt E) := by
  refine N.height_change W hν hc p hl fun η => ?_
  exact N.motion_pair W hν hc p h hp hd hm
    (h₀ (replaceHeight (!k.1) ω η) (by rw [anchor, N.point_replaceHeight]; exact ha))

end Pair

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Nets
end
