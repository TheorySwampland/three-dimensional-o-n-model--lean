module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Frame.Many.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Frame.Pairing.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Frame.Kernel.Four
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Section
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Frame.Many

/-! The rectangle rule passes from a splitting into two groups to the many-hole chart. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Frame

open Set MeasureTheory Filter ProbabilityTheory
open Critical
open Planar.Recovery.Plane (space)
open Planar.Recovery.Plane.Arm.Product (Chart Code Records combine drop combine_left combine_right)
open scoped Classical ProbabilityTheory

variable {ι : Type} [Fintype ι] {μ : FieldLaw 2}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {h : ι → Set ℂ} {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {D : VonNeumannAlgebra H}
    {j : space μ →ₗᵢ[ℂ] H}

/-- The codes of a group of slots, together with the common code. -/
@[expose] def Codes.part (K : Codes μ h) (T : Set ι) (φ : Field 2) : Code × (T → Code) :=
  (K.c φ,fun i => K.x i.val φ)

omit [Fintype ι] in
theorem Codes.measurable_part (K : Codes μ h) (T : Set ι) : Measurable (K.part T) :=
  K.measurable_common.prodMk (measurable_pi_iff.mpr fun i => K.measurable_slot i.val)

private theorem rows_ac (m : Many Ω M D j h) (T : Set ι) (hT : Tᶜ.Nonempty) :
    (m.K.chart m.E m.measurable).base.compProd ((m.K.chart m.E m.measurable).rows T) ≪
      μ.toMeasure.map (m.K.part T) := by
  have := (Measure.isProbabilityMeasure_map_iff m.K.measurable_read.aemeasurable
    (μ := μ.toMeasure)).2 inferInstance
  have hall (I : Set ι) (hI : I.Nonempty) :
      (m.K.chart m.E m.measurable).base.compProd ((m.K.chart m.E m.measurable).rows Iᶜ) ≪
        μ.toMeasure.map (m.K.part Iᶜ) := by
    have hm := ((m.K.chart m.E m.measurable).marginal (μ.toMeasure.map m.K.read)
      (common_law m.K) m.omission hI).2
    rwa [Measure.map_map (Planar.Recovery.Plane.Arm.Product.measurable_drop I) m.K.measurable_read] at hm
  exact (compl_compl T) ▸ hall Tᶜ hT

variable {I : Set ι}

private theorem rows_image (m : Many Ω M D j h) (P : Pairing Ω M D j (group h I) (group h Iᶜ))
    (r : Records (m.K.chart m.E m.measurable) P.q (halves I))
    (hc : m.K.c =ᵐ[μ.toMeasure] r.base ∘ P.record.c)
    (hr : m.K.read =ᵐ[μ.toMeasure] r.map ∘ P.record.read)
    (T : Set ι) (hT : Tᶜ.Nonempty) (l : Fin 2) (hl : ∀ i ∈ T, half I i = l) :
    ∀ᵐ φ ∂μ.toMeasure, (m.K.chart m.E m.measurable).rows T (m.K.c φ) ≪
      (P.q.slot l (P.record.c φ)).map
        (fun a (i : T) => r.slot i.val (P.record.c φ) (fun _ => a)) := by
  let ρ := μ.toMeasure.map (m.K.part T)
  have := (Measure.isProbabilityMeasure_map_iff (m.K.measurable_part T).aemeasurable
    (μ := μ.toMeasure)).2 inferInstance
  have hf : ρ.fst = μ.toMeasure.map m.K.c :=
    Measure.fst_map_prodMk m.K.measurable_common (measurable_pi_iff.mpr fun i => m.K.measurable_slot i.val)
  have hκ : (μ.toMeasure.map m.K.c).compProd ρ.condKernel = ρ := by
    rw [← hf]
    exact Measure.disintegrate _ _
  have hset : outside μ (⋃ k, ![group h I,group h Iᶜ] k) = outside μ (⋃ k, h k) := by
    rw [union_pair,group_union]
  obtain ⟨g,hg,eg⟩ := read_code m.K.generates_c (hset ▸ P.record.codes.measurable_c)
  let F (w : Code × Code) (i : T) : Code := r.slot i.val w.1 (fun _ => w.2)
  have hF : Measurable F := measurable_pi_iff.mpr fun i => (r.measurable_slot i.val).comp
    (measurable_fst.prodMk (measurable_pi_iff.mpr fun _ => measurable_snd))
  have heq := slot_eq μ.toMeasure P.record.codes.measurable_common (P.record.codes.measurable_slot l)
    m.K.measurable_common (measurable_pi_iff.mpr fun i : T => m.K.measurable_slot i.val)
    (P.q.slot l) ρ.condKernel (by
      rw [show μ.toMeasure.map P.record.codes.c = P.q.base from P.record.base.symm]
      exact P.record.joint l) hκ r.measurable_base hg hF hc eg (by
        filter_upwards [hr] with φ hφ
        funext i
        have he := congrFun (congrArg Prod.snd hφ) i.val
        change m.K.x i.val φ = r.slot i.val (P.record.c φ) (fun k => P.record.x k.val φ) at he
        rw [he]
        change _ = r.slot i.val (P.record.c φ) (fun _ => P.record.x l φ)
        congr 1
        funext k
        have hk : k.val = half I i.val := k.property
        rw [hk,hl i.val i.property])
  have hac : (m.K.chart m.E m.measurable).base.compProd ((m.K.chart m.E m.measurable).rows T) ≪
      (μ.toMeasure.map m.K.c).compProd ρ.condKernel := by
    rw [hκ]
    exact rows_ac m T hT
  have hrow := ae_of_ae_map m.K.measurable_common.aemeasurable hac.kernel_of_compProd
  filter_upwards [hrow,heq] with φ h₁ h₂
  rwa [h₂] at h₁

omit [Fintype ι] in
private theorem measurable_glue (I : Set ι) :
    Measurable (fun z : Code × (I → Code) × (↥(Iᶜ) → Code) => (z.1,combine I z.2.1 z.2.2)) :=
  measurable_fst.prodMk ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => Code) (· ∈ I)).symm.measurable.comp
    measurable_snd)

/-- Two samples on the support have both or neither of their mixed corners on it. -/
private def rule (I : Set ι) (E : Set (Code × (ι → Code))) :
    Set (Code × (((↥(Iᶜ) → Code) × (↥(Iᶜ) → Code)) × ((I → Code) × (I → Code)))) :=
  {w | (w.1,combine I w.2.2.1 w.2.1.1) ∈ E → (w.1,combine I w.2.2.2 w.2.1.2) ∈ E →
    ((w.1,combine I w.2.2.2 w.2.1.1) ∈ E ↔ (w.1,combine I w.2.2.1 w.2.1.2) ∈ E)}

omit [Fintype ι] in
private theorem measurable_rule {E : Set (Code × (ι → Code))} (hE : MeasurableSet E) :
    MeasurableSet (rule I E) := by
  let Q := Code × (((↥(Iᶜ) → Code) × (↥(Iᶜ) → Code)) × ((I → Code) × (I → Code)))
  have h₁ : Measurable fun w : Q => (w.1,w.2.2.1,w.2.1.1) :=
    measurable_fst.prodMk (measurable_snd.snd.fst.prodMk measurable_snd.fst.fst)
  have h₂ : Measurable fun w : Q => (w.1,w.2.2.2,w.2.1.2) :=
    measurable_fst.prodMk (measurable_snd.snd.snd.prodMk measurable_snd.fst.snd)
  have h₃ : Measurable fun w : Q => (w.1,w.2.2.2,w.2.1.1) :=
    measurable_fst.prodMk (measurable_snd.snd.snd.prodMk measurable_snd.fst.fst)
  have h₄ : Measurable fun w : Q => (w.1,w.2.2.1,w.2.1.2) :=
    measurable_fst.prodMk (measurable_snd.snd.fst.prodMk measurable_snd.fst.snd)
  exact (((measurable_glue I).comp h₁) hE).imp ((((measurable_glue I).comp h₂) hE).imp
    ((((measurable_glue I).comp h₃) hE).iff (((measurable_glue I).comp h₄) hE)))

section Split

variable {q : Chart ι Code Code} {p : Chart (Fin 2) Code Code} (r : Records q p (halves I))

private def inner (c a : Code) (i : I) : Code := r.slot i.val c (fun _ => a)
private def outer (c b : Code) (i : ↥(Iᶜ)) : Code := r.slot i.val c (fun _ => b)

omit [Fintype ι] in
private theorem measurable_inner (c : Code) : Measurable (inner r c) :=
  measurable_pi_iff.mpr fun i => (r.measurable_slot i.val).comp
    (measurable_const.prodMk (measurable_pi_iff.mpr fun _ => measurable_id))

omit [Fintype ι] in
private theorem measurable_outer (c : Code) : Measurable (outer r c) :=
  measurable_pi_iff.mpr fun i => (r.measurable_slot i.val).comp
    (measurable_const.prodMk (measurable_pi_iff.mpr fun _ => measurable_id))

omit [Fintype ι] in
private theorem map_glue (c a b : Code) :
    r.map (c,![a,b]) = (r.base c,combine I (inner r c a) (outer r c b)) := by
  refine Prod.ext rfl (funext fun i => ?_)
  change r.slot i c (fun k => ![a,b] k.val) = combine I (inner r c a) (outer r c b) i
  by_cases hi : i ∈ I
  · rw [show combine I (inner r c a) (outer r c b) i = inner r c a ⟨i,hi⟩ from combine_left I _ _ ⟨i,hi⟩]
    change _ = r.slot i c (fun _ => a)
    congr 1
    funext k
    have hk : k.val = half I i := k.property
    rw [hk,half,ite_eq_left hi]
    rfl
  · rw [show combine I (inner r c a) (outer r c b) i = outer r c b ⟨i,hi⟩ from combine_right I _ _ ⟨i,hi⟩]
    change _ = r.slot i c (fun _ => b)
    congr 1
    funext k
    have hk : k.val = half I i := k.property
    rw [hk,half,ite_eq_right hi]
    rfl

omit [Fintype ι] in
private theorem match_ae (hevent : ∀ᵐ z ∂p.law, z ∈ p.event ↔ r.map z ∈ q.event) :
    ∀ᵐ c ∂p.base, ∀ᵐ b ∂p.slot 1 c, ∀ᵐ a ∂p.slot 0 c,
      ((c,![a,b]) ∈ p.event ↔ (r.base c,combine I (inner r c a) (outer r c b)) ∈ q.event) := by
  have ht : MeasurableSet {z | ¬ (z ∈ p.event ↔ r.map z ∈ q.event)} :=
    (p.measurable.iff (r.measurable_map q.measurable)).compl
  have hz := (two_null p ht).mp (ae_iff.mp hevent)
  filter_upwards [Measure.ae_ae_of_ae_compProd hz] with c hc'
  filter_upwards [hc'] with b hb
  have hb' : ∀ᵐ a ∂p.slot 0 c, (c,![a,b]) ∉ {z | ¬ (z ∈ p.event ↔ r.map z ∈ q.event)} :=
    measure_eq_zero_iff_ae_notMem.mp hb
  filter_upwards [hb'] with a ha
  have ha' : (c,![a,b]) ∈ p.event ↔ r.map (c,![a,b]) ∈ q.event := not_not.mp ha
  rwa [map_glue] at ha'

end Split

/-- The rectangle rule for one splitting gives the slice dichotomy of that group. -/
theorem Many.slices [Nonempty ι] (m : Many Ω M D j h) (s : Sector Ω M D j)
    (hopen : ∀ i, IsOpen (h i)) (hne : ∀ i, (h i).Nonempty) (hI : I.Nonempty) (hIc : Iᶜ.Nonempty)
    (P : Pairing Ω M D j (group h I) (group h Iᶜ))
    (hcorner : ∀ᵐ c ∂P.q.base, ∀ᵐ b ∂P.q.slot 1 c, ∀ᵐ b' ∂P.q.slot 1 c, ∀ᵐ a ∂P.q.slot 0 c,
      ∀ᵐ a' ∂P.q.slot 0 c, (c,![a,b]) ∈ P.q.event → (c,![a',b']) ∈ P.q.event →
        ((c,![a',b]) ∈ P.q.event ↔ (c,![a,b']) ∈ P.q.event)) :
    (m.K.chart m.E m.measurable).Slices I := by
  let q := m.K.chart m.E m.measurable
  obtain ⟨r,hc,hr⟩ := m.exists_split s P
  have hmatch := match_ae r (r.event_of_cuts m.e P.e (m.split_cuts s hopen hne hI hIc P r hr))
  have hS : MeasurableSet (rule I m.E) := measurable_rule m.measurable
  let κ : Kernel Code (((↥(Iᶜ) → Code) × (↥(Iᶜ) → Code)) × ((I → Code) × (I → Code))) :=
    (q.rows Iᶜ ×ₖ q.rows Iᶜ) ×ₖ (q.rows I ×ₖ q.rows I)
  have hκ (c : Code) : κ c = ((q.rows Iᶜ c).prod (q.rows Iᶜ c)).prod ((q.rows I c).prod (q.rows I c)) := by
    rw [Kernel.prod_apply,Kernel.prod_apply,Kernel.prod_apply]
  have hbase (p : Code → Prop) (hp : ∀ᵐ c ∂P.q.base, p c) : ∀ᵐ φ ∂μ.toMeasure, p (P.record.c φ) := by
    rw [P.record.base] at hp
    exact ae_of_ae_map P.record.codes.measurable_common.aemeasurable hp
  have hfinal : ∀ᵐ φ ∂μ.toMeasure, ∀ᵐ w ∂κ (m.K.c φ), (m.K.c φ,w) ∈ rule I m.E := by
    filter_upwards [hbase _ hcorner,hbase _ hmatch,hc,
      rows_image m P r hc hr Iᶜ (by rwa [compl_compl]) 1 (fun i hi => ite_eq_right hi),
      rows_image m P r hc hr I hIc 0 (fun i hi => ite_eq_left hi)] with φ h₁ h₂ h₃ h₄ h₅
    have hcc : m.K.c φ = r.base (P.record.c φ) := h₃
    rw [hκ]
    refine ae_four (measurable_outer r (P.record.c φ)) (measurable_inner r (P.record.c φ)) h₄ h₅
      (S := Prod.mk (m.K.c φ) ⁻¹' rule I m.E) (measurable_prodMk_left hS) ?_
    filter_upwards [h₁,h₂] with b h₁b h₂b
    filter_upwards [h₁b,h₂] with b' h₁b' h₂b'
    filter_upwards [h₁b',h₂b,h₂b'] with a h₁a hab hab'
    filter_upwards [h₁a,h₂b,h₂b'] with a' hc'' hab₂ hab₂'
    intro ha hb
    rw [hcc] at ha hb ⊢
    exact hab₂.symm.trans ((hc'' (hab.mpr ha) (hab₂'.mpr hb)).trans hab')
  have hmeas : MeasurableSet {c | κ c (Prod.mk c ⁻¹' (rule I m.E)ᶜ) = 0} :=
    measurableSet_eq_fun (Kernel.measurable_kernel_prodMk_left hS.compl) measurable_const
  have hall : ∀ᵐ c ∂q.base, ∀ᵐ w ∂κ c, (c,w) ∈ rule I m.E :=
    (ae_map_iff (p := fun c => ∀ᵐ w ∂κ c, (c,w) ∈ rule I m.E)
      m.K.measurable_common.aemeasurable hmeas).mpr hfinal
  refine q.slices I (hall.mono fun c hc' => ?_)
  rw [hκ] at hc'
  exact (four_iterate (p := fun w => (c,w) ∈ rule I m.E) hc').mono fun y hy =>
    hy.mono fun y' hy' => hy'.mono fun x hx => hx.mono fun x' hx' => hx'

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
