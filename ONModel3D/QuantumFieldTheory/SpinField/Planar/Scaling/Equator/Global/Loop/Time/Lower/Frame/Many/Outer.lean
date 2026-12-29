module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Frame.Many.Refine
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Frame.Record.Generate
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous

/-! The unsplit slots keep every old positive label after conditioning on the refined exterior. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Frame

open Set MeasureTheory Filter ProbabilityTheory
open Critical
open Planar.Recovery.Plane (space)
open Planar.Recovery.Plane.Footprint (J_mono)
open Planar.Recovery.Plane.Arm.Product (Chart Code Records Omit)
open UniqueCFT.Entropy.PulseWord.Algebra (anti)
open scoped ProbabilityTheory Classical

variable {μ : FieldLaw 2}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {D : VonNeumannAlgebra H} {j : space μ →ₗᵢ[ℂ] H}

/-- Two readings commuting with a local algebra have commuting joint events. -/
private theorem op_two {X Y C : Set ℂ} (P : Pairing Ω M D j X Y) {f₀ f₁ : Code × (Fin 2 → Code) → Code}
    (h₀ : Measurable f₀) (h₁ : Measurable f₁)
    (hc₀ : ∀ s (hs : MeasurableSet s), P.op (f₀ ⁻¹' s) (h₀ hs) ∈ (M C).commutant)
    (hc₁ : ∀ s (hs : MeasurableSet s), P.op (f₁ ⁻¹' s) (h₁ hs) ∈ (M C).commutant)
    {T : Set (Code × Code)} (hT : MeasurableSet T) :
    P.op {z | (f₀ z,f₁ z) ∈ T} ((h₀.prodMk h₁) hT) ∈ (M C).commutant := by
  let φ (z : Code × (Fin 2 → Code)) : Unit × (Fin 2 → Code) := ((),![f₀ z,f₁ z])
  have hφ : Measurable φ := measurable_const.prodMk (measurable_pi_iff.mpr fun i => by
    fin_cases i
    · exact h₀
    · exact h₁)
  let S : Set (Unit × (Fin 2 → Code)) := {y | (y.2 0,y.2 1) ∈ T}
  have hS : MeasurableSet S := (((measurable_pi_apply 0).comp measurable_snd).prodMk
    ((measurable_pi_apply 1).comp measurable_snd)) hT
  refine VonNeumannAlgebra.mem_commutant_iff.mpr fun A hA => ?_
  let L := P.e.U.conjStarAlgEquiv.symm A
  have hL : P.e.U.conjStarAlgEquiv L = A := StarAlgEquiv.apply_symm_apply _ _
  have hpull {U : Set (Code × (Fin 2 → Code))} {hU : MeasurableSet U} (h : P.op U hU ∈ (M C).commutant) :
      Commute L (Planar.Recovery.Plane.Arm.Product.cut P.q.law U hU) := by
    have hc : Commute A (P.op U hU) := VonNeumannAlgebra.mem_commutant_iff.mp h A hA
    simpa only [Pairing.op,StarAlgEquiv.symm_apply_apply] using hc.map P.e.U.conjStarAlgEquiv.symm
  have hall := commute_sides P.q.law φ hφ L (fun k t ht => by
    let t' : Set Code := {a | ((),a) ∈ t}
    have ht' : MeasurableSet t' := measurable_prodMk_left ht
    fin_cases k
    · exact hpull (hc₀ t' ht')
    · exact hpull (hc₁ t' ht')) S hS
  have hc := hall.map P.e.U.conjStarAlgEquiv
  rw [hL] at hc
  exact hc.eq

/-- The law of an image of a conditional slot. -/
private theorem image_law {Φ A B X : Type*} [MeasurableSpace Φ] [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace X] (μ : Measure Φ) [IsProbabilityMeasure μ] {c : Φ → A} {a : Φ → B}
    (hc : Measurable c) (ha : Measurable a) (κ : Kernel A B) [IsMarkovKernel κ]
    (h : (μ.map c).compProd κ = μ.map (fun φ => (c φ,a φ))) {F : A × B → X} (hF : Measurable F) :
    (μ.map c).compProd ((Kernel.id ×ₖ κ).map F) = μ.map (fun φ => (c φ,F (c φ,a φ))) ∧
      ∀ z, ((Kernel.id ×ₖ κ).map F) z = (κ z).map (fun b => F (z,b)) := by
  have : IsProbabilityMeasure (μ.map c) := (Measure.isProbabilityMeasure_map_iff hc.aemeasurable).2 inferInstance
  have : IsMarkovKernel ((Kernel.id ×ₖ κ).map F) := Kernel.IsMarkovKernel.map _ hF
  have hκ (z : A) : ((Kernel.id ×ₖ κ).map F) z = (κ z).map (fun b => F (z,b)) := by
    rw [Kernel.map_apply _ hF,Kernel.prod_apply,Kernel.id_apply,Measure.dirac_prod,
      Measure.map_map hF measurable_prodMk_left]
    rfl
  refine ⟨?_,hκ⟩
  ext S hS
  have hS' : MeasurableSet ((fun p : A × B => (p.1,F p)) ⁻¹' S) := (measurable_fst.prodMk hF) hS
  have hm : Measurable (fun φ => (c φ,F (c φ,a φ))) := hc.prodMk (hF.comp (hc.prodMk ha))
  rw [Measure.compProd_apply hS,Measure.map_apply hm hS]
  calc
    _ = ∫⁻ z, κ z (Prod.mk z ⁻¹' ((fun p : A × B => (p.1,F p)) ⁻¹' S)) ∂μ.map c := by
      refine lintegral_congr fun z => ?_
      have hm : Measurable (fun b => F (z,b)) := hF.comp measurable_prodMk_left
      rw [hκ,Measure.map_apply hm (measurable_prodMk_left hS)]
      rfl
    _ = ((μ.map c).compProd κ) ((fun p : A × B => (p.1,F p)) ⁻¹' S) := (Measure.compProd_apply hS').symm
    _ = _ := by
      rw [h,Measure.map_apply (hc.prodMk ha) hS']
      rfl

variable {h : Fin 4 → Set ℂ} {A B : Set ℂ}

/-- An event of the refined exterior and one old outer slot is missed by fresh samples
as soon as it has zero field probability. -/
private theorem fresh_outer (m : Many Ω M D j h) (m' : Many Ω M D j (divide h A B)) (s : Sector Ω M D j)
    (hAo : IsOpen A) (hAn : A.Nonempty) (hA : A ⊆ h 0) {i : Fin 4} (hi : i ≠ 0) {l : Fin 5}
    (hl : divide h A B l = h i) (hio : IsOpen (h i)) (hin : (h i).Nonempty)
    (P : Pairing Ω M D j (h i) (others h i)) {T : Set (Code × Code)} (hT : MeasurableSet T)
    (hz : μ.toMeasure {φ | (m'.K.c φ,m.K.x i φ) ∈ T} = 0) :
    ∀ᵐ φ ∂μ.toMeasure, (m.K.chart m.E m.measurable).slot i (m.K.c φ) {x | (m'.K.c φ,x) ∈ T} = 0 := by
  obtain ⟨r₀,hc₀,hr₀⟩ := P.exists_records s m.K (m.K.chart m.E m.measurable)
  have hsub : h i ⊆ ⋃ k, divide h A B k := hl ▸ subset_iUnion (divide h A B) l
  have hle : outside μ (⋃ k, divide h A B k) ≤ pulled μ.toMeasure (P.record.x 1) := by
    refine (J_mono (compl_subset_compl.mpr (closure_mono ?_))).trans (P.record.codes.generates_x 1)
    rw [others_one]
    exact hsub
  obtain ⟨F,hF,eF⟩ := read_code hle m'.K.measurable_c
  let f₀ (z : Code × (Fin 2 → Code)) : Code := F (z.2 1)
  let f₁ (z : Code × (Fin 2 → Code)) : Code := own P m.K r₀ (z.1,z.2 0)
  have hf₀ : Measurable f₀ := hF.comp ((measurable_pi_apply 1).comp measurable_snd)
  have hf₁ : Measurable f₁ := (measurable_own P m.K r₀).comp
    (measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd))
  have hown : ∀ᵐ φ ∂μ.toMeasure, f₁ (P.record.read φ) = m.K.x i φ := by
    filter_upwards [hr₀] with φ hφ
    have he := congrFun (congrArg Prod.snd hφ) i
    change m.K.x i φ = (r₀.map (P.record.read φ)).2 i at he
    rw [he,own_eq]
  have hc₀' (t : Set Code) (ht : MeasurableSet t) : P.op (f₀ ⁻¹' t) (hf₀ ht) ∈ (M A).commutant := by
    let t' : Set (Code × Code) := {p | F p.2 ∈ t}
    have ht' : MeasurableSet t' := (hF.comp measurable_snd) ht
    let S : Set (Code × (Fin 5 → Code)) := {z | z.1 ∈ t}
    have hS : MeasurableSet S := measurable_fst ht
    have ho (k : Fin 5) : Omit k S := fun _ _ => Iff.rfl
    have h₁ := (P.restricts s _ (hf₀ ht)).marks s.vacuum
    have h₂ := (m'.restricts S hS).marks s.vacuum
    have he : P.record.read ⁻¹' (f₀ ⁻¹' t) =ᵐ[μ.toMeasure] m'.K.read ⁻¹' S := by
      filter_upwards [eF] with φ hφ
      change F (P.record.x 1 φ) ∈ t ↔ m'.K.c φ ∈ t
      rw [hφ]
      rfl
    have hop : P.op (f₀ ⁻¹' t) (hf₀ ht) = _ :=
      s.unique hio hin (P.second t' ht') (hl ▸ m'.op_omit l S hS (ho l)) he h₁ h₂
    rw [hop]
    exact m'.op_omit 0 S hS (ho 0)
  have hc₁' (t : Set Code) (ht : MeasurableSet t) : P.op (f₁ ⁻¹' t) (hf₁ ht) ∈ (M A).commutant :=
    anti (s.ambient.generated.mono (hA.trans (others_subset (Ne.symm hi))))
      (P.first _ ((measurable_own P m.K r₀) ht))
  have hzero : P.q.law {z | (f₀ z,f₁ z) ∈ T} = 0 := by
    refine P.record.null s P.multipliers _ ((hf₀.prodMk hf₁) hT) hAo hAn
      (op_two P hf₀ hf₁ hc₀' hc₁' hT) ?_
    rw [← hz]
    refine measure_congr ?_
    filter_upwards [eF,hown] with φ h₁ h₂
    change (F (P.record.x 1 φ),f₁ (P.record.read φ)) ∈ T ↔ (m'.K.c φ,m.K.x i φ) ∈ T
    rw [h₂,h₁]
    rfl
  have hfresh := (fresh_null P m.K r₀ hc₀ hr₀ (w := fun p : Code × Code => F p.2)
    (hF.comp measurable_snd) hT).mp hzero
  filter_upwards [hfresh,eF] with φ h₁ h₂
  rw [h₂]
  exact h₁

/-- Refining the first hole keeps the positive labels of the three outer slots. -/
theorem Many.refine_outer (m : Many Ω M D j h) (m' : Many Ω M D j (divide h A B)) (s : Sector Ω M D j)
    (hopen : ∀ i, IsOpen (h i)) (hne : ∀ i, (h i).Nonempty)
    (hAo : IsOpen A) (hAn : A.Nonempty) (hA : A ⊆ h 0)
    (P : ∀ i, Pairing Ω M D j (h i) (others h i))
    (r : Records (m.K.chart m.E m.measurable) (m'.K.chart m'.E m'.measurable) parts)
    (hc : m.K.c =ᵐ[μ.toMeasure] r.base ∘ m'.K.c)
    (hr : m.K.read =ᵐ[μ.toMeasure] r.map ∘ m'.K.read) : r.Outer := by
  intro i hcard
  have hi : i ≠ 0 := by
    rintro rfl
    have h2 : (parts 0).ncard = 2 := Set.ncard_pair (by decide)
    omega
  obtain ⟨l,hl,hld⟩ : ∃ l, parts i = {l} ∧ divide h A B l = h i := by
    fin_cases i
    · exact (hi rfl).elim
    · exact ⟨2,rfl,rfl⟩
    · exact ⟨3,rfl,rfl⟩
    · exact ⟨4,rfl,rfl⟩
  let q := m.K.chart m.E m.measurable
  let q' := m'.K.chart m'.E m'.measurable
  let F (w : Code × Code) : Code := r.slot i w.1 (fun _ => w.2)
  have hF : Measurable F := (r.measurable_slot i).comp
    (measurable_fst.prodMk (measurable_pi_iff.mpr fun _ => measurable_snd))
  obtain ⟨hlaw,happly⟩ := image_law μ.toMeasure m'.K.measurable_common (m'.K.measurable_slot l) (q'.slot l)
    (m'.K.chart_joint m'.E m'.measurable l) hF
  have hx : (fun φ => (m'.K.c φ,F (m'.K.c φ,m'.K.x l φ))) =ᵐ[μ.toMeasure]
      fun φ => (m'.K.c φ,m.K.x i φ) := by
    filter_upwards [hr] with φ hφ
    refine Prod.ext rfl ?_
    have he := congrFun (congrArg Prod.snd hφ) i
    change m.K.x i φ = r.slot i (m'.K.c φ) (fun k => m'.K.x k.val φ) at he
    change r.slot i (m'.K.c φ) (fun _ => m'.K.x l φ) = m.K.x i φ
    rw [he]
    congr 1
    funext k
    have hk : k.val = l := by simpa only [hl,mem_singleton_iff] using k.property
    rw [hk]
  let κ : Kernel Code Code := (q.slot i).comap r.base r.measurable_base
  have : IsMarkovKernel κ := inferInstanceAs (IsMarkovKernel ((q.slot i).comap r.base r.measurable_base))
  have : IsMarkovKernel ((Kernel.id ×ₖ q'.slot l).map F) := Kernel.IsMarkovKernel.map _ hF
  have : IsProbabilityMeasure (μ.toMeasure.map m'.K.c) :=
    (Measure.isProbabilityMeasure_map_iff m'.K.measurable_common.aemeasurable).2 inferInstance
  have hac : (μ.toMeasure.map m'.K.c).compProd κ ≪
      (μ.toMeasure.map m'.K.c).compProd ((Kernel.id ×ₖ q'.slot l).map F) := by
    rw [hlaw,Measure.map_congr hx]
    refine Measure.AbsolutelyContinuous.mk fun T hT hz => ?_
    rw [Measure.map_apply (m'.K.measurable_common.prodMk (m.K.measurable_slot i)) hT] at hz
    rw [Measure.compProd_apply hT,lintegral_map (Kernel.measurable_kernel_prodMk_left hT)
      m'.K.measurable_common]
    refine (lintegral_eq_zero_iff ((Kernel.measurable_kernel_prodMk_left hT).comp
      m'.K.measurable_common)).mpr ?_
    filter_upwards [fresh_outer m m' s hAo hAn hA hi hld (hopen i) (hne i) (P i) hT hz,hc] with φ h₁ h₂
    change q.slot i (r.base (m'.K.c φ)) (Prod.mk (m'.K.c φ) ⁻¹' T) = 0
    rw [show r.base (m'.K.c φ) = m.K.c φ from h₂.symm]
    exact h₁
  filter_upwards [hac.kernel_of_compProd] with c hcc
  rw [happly] at hcc
  let k₀ : parts i := ⟨l,by rw [hl]; exact mem_singleton l⟩
  have hrow : (q'.rows (parts i) c).map (r.slot i c) = (q'.slot l c).map (fun a => F (c,a)) := by
    have hev := (measurePreserving_eval (fun k : parts i => q'.slot k.val c) k₀).map_eq
    have hm : Measurable (fun a => F (c,a)) := hF.comp measurable_prodMk_left
    rw [← show (q'.rows (parts i) c).map (Function.eval k₀) = q'.slot l c from hev,
      Measure.map_map hm (measurable_pi_apply k₀)]
    congr 1
    funext y
    change r.slot i c y = r.slot i c (fun _ => y k₀)
    congr 1
    funext k
    have hk : k = k₀ := Subtype.ext (by simpa only [hl,mem_singleton_iff] using k.property)
    rw [hk]
  rw [hrow]
  exact hcc

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
