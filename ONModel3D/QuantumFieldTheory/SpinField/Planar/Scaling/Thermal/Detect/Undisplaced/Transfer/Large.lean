module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Signed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Large
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Refresh
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Transfer.Survey
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Transfer.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Amount.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Amount.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Root.Plan
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Transfer.Change

/-! Signed changes of a survey read on a far wall. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Chain

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Chain

section

variable {β : ℝ}

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

open Root.Trim

variable {I K : Type} [Fintype I] [Fintype K] {ν : Grid.Law}
    {T : Grid.Table I} {U : Grid.Table K} {e : K ↪ I} {p : Part} {r : ℕ} {M E : ℝ}

variable {X : Observable} {R L : ℝ}

theorem change_affine_bound (f : Option K ≃ I) (hν : Row β ν)
    (hM : 1 ≤ M) (hz : T.pos (f none) = 0) (hy : ∀ j, U.pos j = T.pos (f (some j)))
    (hS : ∀ u, IsBoundedObservable (T.signal u))
    (hV : ∀ i b j, IsBoundedObservable (T.velocity i b j))
    (hT : ∀ u, IsBoundedObservable (U.signal u))
    (hW : ∀ i b j, IsBoundedObservable (U.velocity i b j))
    (hs : ∀ u, DependsOn (T.signal u) (box r : Set Site))
    (ht : ∀ u, DependsOn (U.signal u) (box r : Set Site))
    (hX : Integrable X ν.toMeasure)
    (hr : (∫ σ, |X σ - (Grid.centered ν (fullRead T ν M p) σ -
      Grid.centered ν (fullRead U ν M p) σ)| ∂ν.toMeasure) ≤ R)
    (he : ChangeBound T U e ν M p E) (hL : 0 < L) :
    wallReading β ν X r ≤ R + 2 * E +
      (L * Table.affineCost U.pos (polarization p)
        (Table.changeDistance β ν r f T.signal T.velocity U.signal U.velocity) +
        Table.affineCost U.pos (polarization p) (Table.speedCost ν f T.velocity U.velocity) / L) := by
  have hi : Integrable (Grid.centered ν (fullRead T ν M p)) ν.toMeasure :=
    (fullRead_integrable ν p hM hS hV hs).sub (integrable_const _)
  have hj : Integrable (Grid.centered ν (fullRead U ν M p)) ν.toMeasure :=
    (fullRead_integrable ν p hM hT hW ht).sub (integrable_const _)
  let A := Grid.centered ν (fullRead T ν M p) - Grid.centered ν (fullRead U ν M p)
  let B := positionRead T ν p - positionRead U ν p
  have h₁ : MeanAbs ν.toMeasure (fun σ => X σ - A σ) R := ⟨hX.sub (hi.sub hj), hr⟩
  have h₂ : MeanAbs ν.toMeasure (fun σ => A σ - B σ) (2 * E) :=
    ⟨(hi.sub hj).sub ((positionRead_zero ν p hS hV).1.sub (positionRead_zero ν p hT hW).1),
      he.centered hM hS hV hT hW hs ht⟩
  have hh := (h₁.add h₂).bound
  simp only [sub_add_sub_cancel] at hh
  exact Table.change_affine f _ hν hz hy hS hV hT hW hX hh r hL

end
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Chain
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root.Nets

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Root Stress.Fixed.Construction.Mesh.Root.Nets

section

variable {β : ℝ}

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

variable (N : Nets) (W : Grid.Window) {ν : Grid.Law} {r : ℕ} {ω : Sample} {k : Nets.Label}
    {G P Q L : ℝ}

theorem signed_change (hν : Row β ν) (hc : N.Comparable)
    (r : ℕ) (p : Part) (hG : 0 ≤ G) (hl : N.PatchLong W ν r ω k G)
    (he : Chain.MotionBound (N.largeTable W ν r ω k) ν p P)
    (hf : Chain.MotionBound (N.patchTable W ν r ω k) ν p Q) :
    Chain.ChangeBound (N.largeTable W ν r ω k) (N.patchTable W ν r ω k)
      (N.oldEntry ω k) ν (N.depth k.1) p
      (P + Q + longPrice N.k * N.depth k.1 ^ 12 * G) := by
  let T := N.largeTable W ν r ω k
  let U := N.patchTable W ν r ω k
  obtain ⟨hS, hV, _⟩ := (Nets.survey_bound N) W hν hc r ω k _ T.root
  obtain ⟨hT, hU, _⟩ := (Nets.survey_bound N) W hν hc r ω k _ U.root
  have hm := N.depth_one k.1
  have hL : 1 ≤ 500 * N.depth k.1 := by linarith
  have hy : ∀ j, U.pos j = T.pos (N.oldEntry ω k j) := fun _ => rfl
  have hpos : ∀ i, ‖T.pos i‖ ≤ 500 * N.depth k.1 :=
    N.survey_pos W ν r (Finset.Subset.refl _) T.root
  have hb := Chain.ChangeBound.of_motion p hy hS hV hT hU he hf hL hpos hG
    (hl 2 (Or.inl rfl)) (hl 3 (Or.inr rfl))
  refine ⟨hb.integrable, hb.bound.trans (add_le_add le_rfl ?_)⟩
  have h := N.row_price (ω := ω) (k := k) hc (Finset.Subset.refl _) hG
  unfold longPrice
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (500:ℝ)^3)).trans_eq ?_)
  · exact le_of_eq (by ring)
  ring

theorem signed_wall_direct (hν : Row β ν) (hc : N.Comparable)
    (p : Part) (hr : 6 * N.reach ≤ r) (ha : N.anchor ω k = 0)
    (hg : Chain.ChangeBound (N.largeTable W ν r ω k) (N.patchTable W ν r ω k)
      (N.oldEntry ω k) ν (N.depth k.1) p G) (hL : 0 < L) :
    wallReading β ν (total r (N.changes W ν p k.1 ω)) r ≤
      N.splitCost W ν p r ω k + 2 * G +
        (L * (Nets.affineChange β N) W ν r p ω k + speedPrice N.k W * N.depth k.1 ^ 4 / L) := by
  let T := N.largeTable W ν r ω k
  let U := N.patchTable W ν r ω k
  obtain ⟨hS, hV, hs⟩ := (Nets.survey_bound N) W hν hc r ω k _ T.root
  obtain ⟨hT, hU, ht⟩ := (Nets.survey_bound N) W hν hc r ω k _ U.root
  have hx := (Nets.total_split_le N) W hν hc p hr ha
  have hu := Chain.change_affine_bound (T := T) (U := U) (N.insertEquiv ω k) hν
    (N.depth_one k.1) (N.mark_zero W ν r ω k) (N.patch_pos W ν r ω k)
    hS hV hT hU hs ht ((Nets.changes_integrable N) W hν hc (by omega) p k.1 ω) hx
    hg hL
  exact hu.trans (add_le_add le_rfl (add_le_add le_rfl
    (div_le_div_of_nonneg_right ((Nets.speed_bound N) W hν hc r p ω k) hL.le)))

end

section

variable {β : ℝ}

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

variable (N : Nets) (W : Grid.Window) {ν : Grid.Law} {r : ℕ}

theorem wall_integrable (hν : Row β ν) (hc : N.Comparable)
    (hr : 2 * N.reach ≤ r) (hr' : 0 < r) (he : Function.Even W.value) (p : Part) (b : Bool) :
    Integrable (fun ω => wallReading β ν (total r (N.changes W ν p b ω)) r)
      (N.palmLaw b).toMeasure := by
  have h := (Nets.planBound N) W hν hc p b hr (fun t => N.depth_le hc t b) he
  refine wallReading_integrable (preservesWall_state hν r) hr' ?_ ?_ ?_
  · simp only [total, Finset.sum_apply]
    exact Finset.measurable_fun_sum _ h.measurable
  · simp only [total, Finset.sum_apply]
    exact integrable_finsetSum _ fun u hu => (h.state u hu).integrable (by norm_num)
  intro ω σ τ ht
  simp only [total, Finset.sum_apply]
  exact Finset.sum_congr rfl fun u hu => h.support u hu ω ht

variable {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} [IsProbabilityMeasure ρ]
    {q : Sample × Ω → Sample} {B : ℝ}

private theorem refresh_le {Ξ : Type*} [MeasurableSpace Ξ] {π : Measure Ξ}
    [IsProbabilityMeasure π] {g : Ξ × Ω → Ξ} {F : Ξ → ℝ}
    (hq : MeasurePreserving g (π.prod ρ) π) (hi : Integrable F π)
    (hb : ∀ᵐ ω ∂π, (∫ η, F (g (ω, η)) ∂ρ) ≤ B) : (∫ ω, F ω ∂π) ≤ B := by
  have hm := hq.integrable_comp_of_integrable hi
  have hmap := integral_map hq.aemeasurable (f := F) (by
    rw [hq.map_eq]
    exact hi.aestronglyMeasurable)
  rw [hq.map_eq] at hmap
  refine hmap.trans_le ?_
  change Integrable (fun z => F (g z)) (π.prod ρ) at hm
  rw [integral_prod _ hm]
  refine (integral_mono_ae hm.integral_prod_left (integrable_const B) ?_).trans_eq ?_
  · exact hb
  rw [integral_const, probReal_univ, one_smul]

/-- A measure preserving refresh leaves the Palm average of the signed
wall bound unchanged. A position witnessing the gate may be chosen
after the outer integral has been disintegrated. -/
theorem wall_average (hν : Row β ν) (hc : N.Comparable)
    (hr : 2 * N.reach ≤ r) (hr' : 0 < r) (he : Function.Even W.value) (p : Part) (b : Bool)
    (hq : MeasurePreserving q ((N.palmLaw b).toMeasure.prod ρ) (N.palmLaw b).toMeasure)
    (hb : ∀ ω i, N.anchor ω (b,i) = 0 →
      (∫ η, wallReading β ν (total r (N.changes W ν p b (q (ω,η)))) r ∂ρ) ≤ B) :
    (∫ ω, wallReading β ν (total r (N.changes W ν p b ω)) r ∂(N.palmLaw b).toMeasure) ≤ B := by
  let F := fun ω => wallReading β ν (total r (N.changes W ν p b ω)) r
  have hi : Integrable F (N.palmLaw b).toMeasure := (Nets.wall_integrable N) W hν hc hr hr' he p b
  refine refresh_le hq hi ?_
  filter_upwards [N.gate_ae b] with ω hω
  obtain ⟨i, hi'⟩ := hω
  exact hb ω i hi'

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root.Nets
end
