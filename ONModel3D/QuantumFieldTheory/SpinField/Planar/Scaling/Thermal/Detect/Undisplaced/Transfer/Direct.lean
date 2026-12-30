module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Schedule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Direct
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Chain.Sensor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Grid.Channel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Grid.Survey
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Transfer.Accurate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Amount.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Root.Plan
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Transfer.Signed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Transfer.Height
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Transfer.Large
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Transfer.Survey

/-! A mean insertion is read on a far wall. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root.Nets

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Root Stress.Fixed.Construction.Mesh.Root.Nets

section

variable {β : ℝ}

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open Chain.Report Chain.Variation

variable (N : Nets) (W : Grid.Window) {ν : Grid.Law} {r L : ℕ} {R D : ℝ}
    {ω : Sample} {k : Nets.Label} {S : Finset Nets.Label}

theorem survey_motion (hν : Row β ν) (hc : N.Comparable)
    (hs : S ⊆ N.enlarged ω k) (j : ↥S) (p : Part)
    (h : Chain.Report.Schedule β ν W N.k R D L) (hp : PriceAt N.k W L)
    (hd : N.depth k.1 ≤ Real.exp (L : ℝ))
    (hm : (Fintype.card (↥S × Fin 2) : ℝ) ≤ (L : ℝ))
    (h₀ : Chain.Central (N.surveyAcceleration W ν r ω k S j) ν L) :
    Chain.MotionBound (N.survey W ν r ω k S j) ν p (Real.exp (-(L : ℝ))) := by
  obtain ⟨hS, hv, hu⟩ := (Nets.controlled_survey N) W hν hc hs r j
  have hsign (i : ↥S × Fin 2) :
      Posterior.Controlled ν (Signal.rate (27 * W.price N.k ^ 2)) (max 2 (27 * W.price N.k ^ 2))
        ((N.survey W ν r ω k S j).signal i) :=
    (Grid.Window.controlled_channel W) hν N.hk (N.length_four _) (N.height_le _ _) (Or.inl rfl) _ _ _ _
  have h₁ := N.depth_one k.1
  have h₂ := motionRate_pos W N.k
  have h₃ := motionBudget_one W N.k
  have hR : 0 < motionRate N.k W / N.depth k.1 ^ 4 := by positivity
  have hB : 1 ≤ motionBudget N.k W * N.depth k.1 ^ 4 :=
    one_le_mul_of_one_le_of_one_le h₃ (one_le_pow₀ h₁)
  have hz : 1 ≤ 500 * N.depth k.1 := by linarith
  have ht := Chain.Central.motion (T := N.survey W ν r ω k S j) h₀ p hz h hm
    (N.survey_pos W ν r hs j) hsign hR hB hS hv hu (hp _ ⟨h₁, hd⟩)
  exact ht.mono (Chain.rowCost_le h.size (zero_le_one.trans hz)
    (mul_le_mul_of_nonneg_left hd (by norm_num)) hm)

end

section

variable {β : ℝ}

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

variable (N : Nets) (W : Grid.Window) {ν : Grid.Law} {r : ℕ}
    {a D q M : ℝ}

variable (β) in
/-- The three input bounds at the common height-averaged scale. -/
def MeanInsertion (ν : Grid.Law) (r : ℕ) (d : ℝ) : Prop :=
  ∀ (p : Part) (ω : Sample) (k : Nets.Label), N.anchor ω k = 0 →
    (∫ η, (Nets.affineChange β N) W ν r p (replaceHeight (!k.1) ω η) k ∂Height.law.toMeasure) ≤
      leverPrice N.k * N.depth k.1 ^ 4 * d ∧
    (∫ η, N.splitCost W ν p r (replaceHeight (!k.1) ω η) k ∂Height.law.toMeasure) ≤ d ∧
    N.HeightChange W ν p r ω k d

theorem wallSmall_of_mean (hν : Row β ν) (hc : N.Comparable)
    (he : Function.Even W.value) (hr : 6 * N.reach ≤ r) (hr' : 0 < r)
    (hm : 1 ≤ M) (hmax : ∀ b, N.depth b ≤ 4 * M)
    (ha : 0 ≤ a) (hD : 0 ≤ D) (hq : 0 ≤ q)
    (hh : (Nets.MeanInsertion β N) W ν r (D * M ^ q * Real.exp (-(a * M)))) :
    (Nets.WallSmall β N) W ν r (a / 2) (gainPrice N.k W D) (q + 4) M := by
  intro p b
  refine (Nets.wall_average N) W hν hc (by omega) hr' he p b
    (N.preserving_replaceHeight b (!b)) ?_
  intro ω i hi
  obtain ⟨hb, hu, hv⟩ := hh p ω (b,i) hi
  exact ((Nets.signed_height_of_mean N) W hν hc p hr hi hb
    ((Nets.integrable_splitCost N) W hν hc p r ω (b,i) (!b)) hu hv
    (Real.exp_pos (a / 2 * M))).trans
      (gain_bound N.k W hm ha hD hq (zero_le_one.trans (N.depth_one b)) (hmax b))

section Pair

variable {L : ℕ} {R : ℝ} {ω : Sample} {k : Nets.Label}

theorem motion_pair (hν : Row β ν) (hc : N.Comparable)
    (p : Part) (h : Chain.Report.Schedule β ν W N.k R D L) (hp : PriceAt N.k W L)
    (hd : N.depth k.1 ≤ Real.exp (L : ℝ))
    (hm : patchCapacity N.k * N.depth k.1 ^ 3 ≤ (L : ℝ))
    (h₀ : N.CentralPair W ν r L ω k) :
    Chain.MotionBound (N.largeTable W ν r ω k) ν p (Real.exp (-(L : ℝ))) ∧
      Chain.MotionBound (N.patchTable W ν r ω k) ν p (Real.exp (-(L : ℝ))) := by
  have hi : N.enlarged ω k ⊆ N.enlarged ω k := Finset.Subset.refl _
  have hj : N.patch ω k ⊆ N.enlarged ω k := Finset.subset_insert _ _
  exact ⟨(Nets.survey_motion N) W hν hc hi _ p h hp hd (N.patch_card_le hc hi hm) h₀.1,
    (Nets.survey_motion N) W hν hc hj _ p h hp hd (N.patch_card_le hc hj hm) h₀.2⟩

theorem pair_height (hν : Row β ν) (hc : N.Comparable)
    (p : Part) (h : Chain.Report.Schedule β ν W N.k R D L) (hp : PriceAt N.k W L)
    (hd : N.depth k.1 ≤ Real.exp (L : ℝ))
    (hm : patchCapacity N.k * N.depth k.1 ^ 3 ≤ (L : ℝ))
    (ha : N.anchor ω k = 0)
    (h₀ : ∀ z, N.anchor z k = 0 → N.CentralPair W ν r L z k)
    {E : ℝ} (hl : N.MeanLong W ν r ω k E) :
    N.HeightChange W ν p r ω k (2 * Real.exp (-(L : ℝ)) +
      correctionPrice N.k W * N.depth k.1 ^ 33 * Real.sqrt E) := by
  refine (Nets.height_change N) W hν hc p hl fun η => ?_
  exact (Nets.motion_pair N) W hν hc p h hp hd hm
    (h₀ (replaceHeight (!k.1) ω η) (by rw [anchor, N.point_replaceHeight]; exact ha))

end Pair

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root.Nets
end
