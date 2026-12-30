module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Info.Sparse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Block.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Block.Score
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Block.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Block.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Block.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Block.Product

/-! Rare defects of separated blocks in every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root.Block

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Root Stress.Fixed.Construction.Mesh.Root.Block

variable {β : ℝ}

open MeasureTheory ProbabilityTheory Critical NonGaussian Filter StatisticalMechanics
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open Gap.Report (Test)
open Posterior

open QFTInfra.Foundation Height.Distance
open scoped Classical

variable {I : Type} {N : Nets} {W : Grid.Window} {ν : Grid.Law} {r : ℕ}
    {ω : Nets.Sample} {b : Bool} {j : I → Nets.Label} {c : Site} {L n : ℕ}
    {bad : Finset Site} {A : Site → Finset I} {S : Profile → I × Fin 2 → Observable}
    (d : Display N W ν r ω b j c L n bad A S)

variable (β) in
def SparseControl (ν : Grid.Law) (ε ξ : ℝ) : Prop :=
  ∀ {I : Type} [Fintype I] (N : Nets) (W : Grid.Window) (r : ℕ) (ω : Nets.Sample)
    (b : Bool) (w : Point 2) (j : I → Nets.Label) (A : Site → Finset I) (c : Site) (L : ℕ)
    (D : Finset Site), (D : Set Site).Pairwise (fun v u => 64 < ‖v-u‖) →
    0 < N.D → N.length b * N.D ≤ width L →
    (∀ v ∈ D, Panel N r ω b j (A v) c L v) →
    (∀ v ∈ D, ∀ J ∈ pinsets v, smallAt β N W ν r ω b j (A v) c L v w J ≤ ξ) →
    (∫ p : Draw Height.Table I, ∏ v ∈ D, localMark β N W ν r ω b j (A v) c L v w p.2 p.1
      ∂ν.toMeasure.prod (Height.uniform.prod (Grid.noise I))) ≤ ε ^ D.card

private theorem product_test (F : Site → Input I → Observable)
    (hm : ∀ v, Measurable (Function.uncurry (F v)))
    (hr : ∀ v η σ, F v η σ ∈ Set.Icc (0 : ℝ) 1) (D : Finset Site) :
    Gap.Report.Test (fun p : Draw Height.Table I => ∏ v ∈ D, F v p.2 p.1) 1 := by
  refine ⟨Finset.measurable_fun_prod _ fun v _ =>
    (hm v).comp (measurable_snd.prodMk measurable_fst), fun p => ?_⟩
  rw [abs_of_nonneg (Finset.prod_nonneg fun v _ => (hr v p.2 p.1).1)]
  exact Finset.prod_le_one₀ (fun v _ => (hr v p.2 p.1).1) fun v _ => (hr v p.2 p.1).2

theorem sparseControl (ht : Current.BoundedTwist) {ε : ℝ} (hε : 0 < ε) :
    ∃ ξ : ℝ, 0 < ξ ∧ ∀ (β : ℝ) (ν : Grid.Law), Row β ν → SparseControl β ν ε ξ := by
  obtain ⟨P,hP,h⟩ := physical ht
  let ξ := ε / (P * pinCost)
  have hξ : 0 < ξ := div_pos hε (mul_pos hP pinCost_pos)
  refine ⟨ξ,hξ,?_⟩
  intro β ν hν I _ N W r ω b w j A c L D hd hD hs ha he
  let F := fun v => localMark β N W ν r ω b j (A v) c L v w
  have hn (v) (hv : v ∈ D) (i) (hi : i ∈ A v) : Near c L v (N.point ω (j i)) := by
    obtain ⟨x,hx,hx'⟩ := (ha v hv).incident i hi
    exact near_of_meets ((ha v hv).fits _) hx hx'
  have hm (v) : Measurable (Function.uncurry (F v)) :=
    localMark_measurable (c := c) (L := L) (v := v) N W ν r ω b j (A v) w
  have hr (v η σ) : F v η σ ∈ Set.Icc (0 : ℝ) 1 :=
    localMark_range (c := c) (L := L) (v := v) N W ν r ω b j (A v) w η σ
  have hi := (product_test F hm hr D).integrable
    (ν.toMeasure.prod (Height.uniform.prod (Grid.noise I)))
  have hm' := h β ν hν N ω b w j A L c D hd hD hs hn F (pinCost * ξ)
    (fun v _ => hm v) (fun v _ => hr v)
    (fun v hv => Panel.localMark_support W ν w (ha v hv))
    (fun v _ => localMark_uses (c := c) (L := L) (v := v) N W ν r ω b j (A v) w)
    (fun v hv => localMark_mean W ν w N r ω b j (A v) c L v hξ.le (he v hv))
  have hmul : P * (pinCost * ξ) = ε := by
    rw [← mul_assoc]
    exact mul_div_cancel₀ _ (mul_pos hP pinCost_pos).ne'
  rw [hmul] at hm'
  exact (integral_prod _ hi).trans_le hm'

variable [Fintype I] {ε ξ C : ℝ} {P Q : Finset Site}

include d in
theorem Display.phase (hν : IsGibbsState β ν)
    (hc : Probe.Exceptions ε C) (hs : SparseControl β ν ε ξ)
    (hP : P ⊆ region c L (core n)) (hQ : Disjoint Q (region c L (interior n)))
    (hD : 0 < N.D) (hl : N.length b * N.D ≤ width L)
    (w : Point 2) (he : ∀ v ∈ interior n, v ∉ bad →
      ∀ J ∈ pinsets v, smallAt β N W ν r ω b j (A v) c L v w J ≤ ξ) :
    (∫ η, Height.Endpoint.tv ν (S (Height.level N.k N.D (w,η))) P Q ∂Height.uniform)
      ≤ averagePrice C bad.card n := by
  have hh : Measurable (Height.level N.k N.D) :=
    Measurable.of_eval (Height.measurable_level N.k N.D)
  let f := fun η => Height.level N.k N.D (w,η)
  have hf : Measurable f := hh.comp measurable_prodMk_left
  refine report_estimate hν Height.uniform hc hP hQ (S := fun η => S (f η))
    (fun i => (d.measurable i).comp ((hf.comp measurable_fst).prodMk measurable_snd))
    (fun η => d.fixed (f η)) (fun η => d.local_row (f η)) (fun η => (Display.rate d) (f η))
    bad ((Display.measurable_rate d) w) (fun _ hv η => (Display.rate_zero d) hv (f η)) ?_
  intro D hsub hd hb
  have ho (v) (hv : v ∈ D) := Finset.disjoint_left.mp hb hv
  refine (le_of_eq (integral_congr_ae (Filter.Eventually.of_forall ?_))).trans
    (hs N W r ω b w j A c L D hd hD hl (fun v hv => d.coverage v (hsub hv) (ho v hv))
      (fun v hv => he v (hsub hv) (ho v hv)))
  intro p
  exact Finset.prod_congr rfl fun v hv => (Display.rate_eq d) (hsub hv) (ho v hv) w p

include d in
theorem Display.average (hν : IsGibbsState β ν)
    (hc : Probe.Exceptions ε C) (hs : SparseControl β ν ε ξ)
    (hP : P ⊆ region c L (core n)) (hQ : Disjoint Q (region c L (interior n)))
    (hD : 0 < N.D) (hl : N.length b * N.D ≤ width L)
    (he : ∀ v ∈ interior n, v ∉ bad → ∀ w ∈ Root.cell,
      ∀ J ∈ pinsets v, smallAt β N W ν r ω b j (A v) c L v w J ≤ ξ) :
    (∫ η, Height.Endpoint.tv ν (S (Height.level N.k N.D η)) P Q ∂Height.law.toMeasure)
      ≤ averagePrice C bad.card n := by
  have hh : Measurable (Height.level N.k N.D) :=
    Measurable.of_eval (Height.measurable_level N.k N.D)
  have ht := Height.Variation.tv_test ν (S := S) d.measurable P Q
  have hi := (ht.comp hh).integrable (offsetLaw.toMeasure.prod Height.uniform)
  have : SFinite Height.uniform := @instSFiniteOfSigmaFinite _ _ _ inferInstance
  refine (integral_prod _ hi).trans_le ?_
  have ha : ∀ᵐ w ∂offsetLaw.toMeasure, w ∈ Root.cell := ae_restrict_mem measurableSet_cell
  refine (integral_mono_ae hi.integral_prod_left (integrable_const (averagePrice C bad.card n))
    ?_).trans_eq ?_
  · filter_upwards [ha] with w hw
    exact (Display.phase d) hν hc hs hP hQ hD hl w (fun v hv hb => he v hv hb w hw)
  · rw [integral_const,probReal_univ,one_smul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root.Block
end
