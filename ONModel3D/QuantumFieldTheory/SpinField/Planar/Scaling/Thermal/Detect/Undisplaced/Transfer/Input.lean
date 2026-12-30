module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Input
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Chain.Sensor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Root.Plan
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Transfer.Direct
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Transfer.Survey
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Height.Variation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Transfer.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Chain.Survey

/-! Sector estimates give all inputs of the signed insertion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root.Nets

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Root Stress.Fixed.Construction.Mesh.Root.Nets

section

variable {β : ℝ}

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

variable (N : Nets) (W : Grid.Window) {ν : Grid.Law} {r L : ℕ}
    {R A a D q M d E : ℝ}

variable (β) in
/-- Input at a single height-averaged scale. The long and short
comparison errors are measured before taking the square root. -/
structure InputAt (ν : Grid.Law) (r L : ℕ) (d E : ℝ) : Prop where
  centers : ∀ ω k, N.anchor ω k = 0 → N.CentralPair W ν r L ω k
  long : ∀ ω k, N.anchor ω k = 0 → N.MeanLong W ν r ω k E
  split : ∀ p ω k, N.anchor ω k = 0 →
    (∫ η, N.splitCost W ν p r (replaceHeight (!k.1) ω η) k ∂Height.law.toMeasure) ≤
      splitMeanPrice N.k W * N.depth k.1 ^ 27 * Real.sqrt E
  first : ∀ p ω k, N.anchor ω k = 0 →
    (∫ η, (Nets.affineChange β N) W ν r p (replaceHeight (!k.1) ω η) k ∂Height.law.toMeasure) ≤
      leverPrice N.k * N.depth k.1 ^ 4 * d

theorem mean_insertion (hν : Row β ν) (hc : N.Comparable)
    (hM : 1 ≤ M) (hmax : ∀ b, N.depth b ≤ 4 * M)
    (h : Chain.Report.Schedule β ν W N.k R A L) (hp : PriceAt N.k W L)
    (hexp : ∀ b, N.depth b ≤ Real.exp (L : ℝ))
    (hcount : ∀ b, patchCapacity N.k * N.depth b ^ 3 ≤ (L : ℝ))
    (hE : Real.sqrt E ≤ d) (hL : Real.exp (-(L : ℝ)) ≤ d)
    (h₀ : (Nets.InputAt β N) W ν r L d E) :
    (Nets.MeanInsertion β N) W ν r (insertionPrice N.k W * M ^ 33 * d) := by
  intro p ω k hk
  have hd := (Real.sqrt_nonneg E).trans hE
  obtain ⟨h₁, h₂, h₃⟩ := insertion_price N.k W hM (N.depth_one k.1) (hmax k.1) hd hE hL
  have hprice := leverPrice_pos N.k
  refine ⟨(h₀.first p ω k hk).trans (mul_le_mul_of_nonneg_left h₁ (by positivity)),
    (h₀.split p ω k hk).trans h₂, ?_⟩
  exact ((Nets.pair_height N) W hν hc p h hp (hexp k.1) (hcount k.1) hk
    (fun z => h₀.centers z k) (h₀.long ω k hk)).mono h₃

theorem wallSmall_of_inputs (hν : Row β ν) (hc : N.Comparable)
    (he : Function.Even W.value) (hr : 6 * N.reach ≤ r) (hr' : 0 < r)
    (hm : 1 ≤ M) (hmax : ∀ b, N.depth b ≤ 4 * M)
    (h : Chain.Report.Schedule β ν W N.k R A L) (hp : PriceAt N.k W L)
    (hexp : ∀ b, N.depth b ≤ Real.exp (L : ℝ))
    (hcount : ∀ b, patchCapacity N.k * N.depth b ^ 3 ≤ (L : ℝ))
    (ha : 0 ≤ a) (hD : 0 ≤ D) (hq : 0 ≤ q)
    (hE : Real.sqrt E ≤ D * M ^ q * Real.exp (-(a * M)))
    (hL : Real.exp (-(L : ℝ)) ≤ D * M ^ q * Real.exp (-(a * M)))
    (h₀ : (Nets.InputAt β N) W ν r L (D * M ^ q * Real.exp (-(a * M))) E) :
    (Nets.WallSmall β N) W ν r (a / 2) (gainPrice N.k W (insertionPrice N.k W * D)) (q + 37) M := by
  have ht := (Nets.mean_insertion N) W hν hc hm hmax h hp hexp hcount hE hL h₀
  have hM := zero_lt_one.trans_le hm
  rw [show q + 37 = (q + 33) + 4 by ring]
  refine (Nets.wallSmall_of_mean N) W hν hc he hr hr' hm hmax ha
    (mul_nonneg (insertionPrice_pos N.k W).le hD) (by positivity) ?_
  rw [Real.rpow_add hM, Real.rpow_ofNat]
  convert ht using 1
  ring

end

section

variable {β : ℝ}

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

variable (N : Nets) (W : Grid.Window) {ν : Grid.Law} {r L : ℕ} {d E : ℝ}

theorem inputAt_of_pair (hν : Row β ν) (hc : N.Comparable)
    (hr : 6 * N.reach ≤ r) (hM : ∀ b, 65536 ≤ N.depth b)
    (hE : 0 ≤ E) (hd : 2 * E ≤ d)
    (hp : ∀ ω k, N.anchor ω k = 0 → N.CentralPair W ν r L ω k)
    (hs : ∀ ω k, N.anchor ω k = 0 → N.SectorTV W ν r ω k E) :
    (Nets.InputAt β N) W ν r L d E := by
  have h₀ : 102 * N.width ≤ (N.reach : ℝ) := Nat.le_ceil _
  have h₁ : 0 < N.reach := (Nat.cast_pos (α := ℝ)).mp (by linarith [N.width_four])
  have hr' : 1 ≤ r := by omega
  have hd' : 0 ≤ d := (mul_nonneg zero_le_two hE).trans hd
  exact ⟨hp, fun ω k ha => (hs ω k ha).meanLong hM,
    fun p ω k ha => (Nets.splitCost_mean_tv N) W hν hc p (hs ω k ha).split,
    fun p ω k ha => (Nets.affineChange_height_tv N) W ν r p hν hr' hc (!k.1) ω k hd'
      ((hs ω k ha).spin hr ha hE hd)⟩

theorem inputAt_of_survey (hν : Row β ν) (hc : N.Comparable)
    (hr : 6 * N.reach ≤ r) (hM : ∀ b, 65536 ≤ N.depth b)
    (hE : 0 ≤ E) (hd : 2 * E ≤ d)
    (hcount : ∀ b, patchCapacity N.k * N.depth b ^ 3 ≤ (L : ℝ))
    (hp : ∀ ω k, N.anchor ω k = 0 → ∀ S, S ⊆ N.enlarged ω k → ∀ j : ↥S,
      (Fintype.card (↥S × Fin 2) : ℝ) ≤ (L : ℝ) →
      Chain.Central (N.surveyAcceleration W ν r ω k S j) ν L)
    (hs : ∀ ω k, N.anchor ω k = 0 → N.SectorTV W ν r ω k E) :
    (Nets.InputAt β N) W ν r L d E := by
  refine (Nets.inputAt_of_pair N) W hν hc hr hM hE hd ?_ hs
  intro ω k ha
  have hi : N.enlarged ω k ⊆ N.enlarged ω k := Finset.Subset.refl _
  have hj : N.patch ω k ⊆ N.enlarged ω k := Finset.subset_insert _ _
  exact ⟨hp ω k ha _ hi _ (N.patch_card_le hc hi (hcount k.1)),
    hp ω k ha _ hj _ (N.patch_card_le hc hj (hcount k.1))⟩

end

section

variable {β : ℝ}

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

variable (N : Nets) (W : Grid.Window) {ν : Grid.Law} {r L : ℕ} {d E D : ℝ}

theorem inputAt_of_sector (hν : Row β ν) (hc : N.Comparable)
    (hr : 6 * N.reach ≤ r) (hM : ∀ b, 65536 ≤ N.depth b)
    (hE : 0 ≤ E) (hd : 2 * E ≤ d)
    (hsch : ∀ b, Chain.Report.Schedule β ν W N.k (N.length b) D L)
    (hv : Chain.Variation.ModestAt W N.k (L : ℝ))
    (hexp : ∀ b, N.depth b ≤ Real.exp (L : ℝ))
    (hcount : ∀ b, patchCapacity N.k * N.depth b ^ 3 ≤ (L : ℝ))
    (hs : ∀ ω k, N.anchor ω k = 0 → N.SectorTV W ν r ω k E) :
    (Nets.InputAt β N) W ν r L d E :=
  (Nets.inputAt_of_survey N) W hν hc hr hM hE hd hcount
    (fun _ k ha _ hS j => (Nets.survey_central N) W hc hr ha hS j
      (hsch k.1) hv (hexp k.1)) hs
end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root.Nets
end
