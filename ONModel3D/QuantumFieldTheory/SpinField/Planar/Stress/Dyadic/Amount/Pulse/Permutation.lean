module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Excess

/-! A reference kernel incurs a precise extra cost beyond conditional entropy. Private processing can only reduce this entropy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse

open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped ProbabilityTheory ENNReal

section

open StatisticalMechanics.PhaseDiagram.XY.Current (localKL project_kernel)

variable {X Z Y W : Type} [MeasurableSpace X] [MeasurableSpace Z]
    [MeasurableSpace Y] [MeasurableSpace W]
    [StandardBorelSpace Y] [Nonempty Y]

omit [StandardBorelSpace Y] [Nonempty Y] in
theorem product_kernel (q : Kernel Z X) (k : Kernel Z Y)
    [IsSFiniteKernel q] [IsSFiniteKernel k] :
    q ⊗ₖ k.comap Prod.fst measurable_fst = q ×ₖ k := by
  refine Kernel.ext fun z => Measure.ext fun s hs => ?_
  rw [Kernel.compProd_apply hs,Kernel.prod_apply,Measure.prod_apply hs]
  rfl

def switch (p : (Z × X) × Y) : (Z × Y) × X := ((p.1.1,p.2),p.1.2)

omit [StandardBorelSpace Y] [Nonempty Y] in
@[fun_prop]
theorem measurable_switch : Measurable (switch : (Z × X) × Y → (Z × Y) × X) :=
  (measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd

omit [StandardBorelSpace Y] [Nonempty Y] in
theorem switch_product (μ : Measure Z) [IsFiniteMeasure μ]
    (q : Kernel Z X) (k : Kernel Z Y) [IsMarkovKernel q] [IsMarkovKernel k] :
    (μ ⊗ₘ q ⊗ₘ k.comap Prod.fst measurable_fst).map switch =
      μ ⊗ₘ k ⊗ₘ q.comap Prod.fst measurable_fst := by
  rw [← Measure.compProd_assoc,← Measure.compProd_assoc (κ := k),
    product_kernel,product_kernel,← Kernel.map_prod_swap q k,
    Measure.compProd_map measurable_swap,
    Measure.map_map measurable_switch (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

def tag (z : X → Z) (p : X × Y) : (Z × Y) × X := ((z p.1,p.2),p.1)

omit [StandardBorelSpace Y] [Nonempty Y] in
@[fun_prop]
theorem measurable_tag {z : X → Z} (hz : Measurable z) :
    Measurable (tag z : X × Y → (Z × Y) × X) :=
  ((hz.comp measurable_fst).prodMk measurable_snd).prodMk measurable_fst

omit [StandardBorelSpace Y] [Nonempty Y] in
theorem tag_product (ν : Measure X) [IsFiniteMeasure ν] {z : X → Z} (hz : Measurable z)
    (k : Kernel Z Y) (q : Kernel Z X) [IsMarkovKernel k] [IsMarkovKernel q]
    (h : ν.map (fun x => (z x,x)) = ν.map z ⊗ₘ q) :
    (ν ⊗ₘ k.comap z hz).map (tag z) =
      (ν.map z ⊗ₘ k) ⊗ₘ q.comap Prod.fst measurable_fst := by
  have hm : Measurable fun x => (z x,x) := hz.prodMk measurable_id
  rw [← switch_product,← h,← project_kernel ν _ hm,
    Measure.map_map measurable_switch (hm.prodMap measurable_id)]
  rfl

end

section

open StatisticalMechanics.PhaseDiagram.XY.Current (localKL project_kernel)

variable {X Z Y W : Type} [MeasurableSpace X] [MeasurableSpace Z]
    [MeasurableSpace Y] [MeasurableSpace W]
    [StandardBorelSpace Y] [Nonempty Y]

variable [StandardBorelSpace X] [Nonempty X]
    (M : Measure (X × Y)) [IsFiniteMeasure M] {z : X → Z} (hz : Measurable z)
    (k : Kernel Z Y) [IsMarkovKernel k]

include hz in
omit [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Y] [Nonempty Y] in
theorem kl_tag (N : Measure (X × Y)) [IsFiniteMeasure N] :
    klDiv (M.map (tag z)) (N.map (tag z)) = klDiv M N := by
  refine le_antisymm (klDiv_map_le M N (measurable_tag hz)) ?_
  have hr : Measurable (fun q : (Z × Y) × X => (q.2,q.1.2)) :=
    measurable_snd.prodMk measurable_fst.snd
  have he := klDiv_map_le (M.map (tag z)) (N.map (tag z)) hr
  rw [Measure.map_map hr (measurable_tag hz),Measure.map_map hr (measurable_tag hz)] at he
  change klDiv (M.map id) (N.map id) ≤ _ at he
  rwa [Measure.map_id,Measure.map_id] at he

omit [StandardBorelSpace Y] [Nonempty Y] in
private theorem tagged_split :
    localKL M (k.comap z hz) = klDiv (M.map (Prod.map z id)) (M.fst.map z ⊗ₘ k) +
      localKL (M.map (tag z)) ((condDistrib id z M.fst).comap Prod.fst measurable_fst) := by
  have ht := (compProd_map_condDistrib (μ := M.fst) hz.aemeasurable
    measurable_id.aemeasurable).symm
  have he : (M.map (tag z)).fst = M.map (Prod.map z id) := by
    rw [Measure.fst,Measure.map_map measurable_fst (measurable_tag hz)]
    rfl
  rw [localKL, ← kl_tag M hz, tag_product M.fst hz k _ ht,split,he]

theorem excess_formula :
    localKL M (k.comap z hz) = localKL (M.map (Prod.map z id)) k + excess M hz := by
  rw [tagged_split M hz k,excess,tagged_split M hz (M.map (Prod.map z id)).condKernel,
    ← fst_pair M hz,Measure.disintegrate _ (M.map (Prod.map z id)).condKernel,
    klDiv_self,zero_add]
  rfl

theorem excess_min :
    excess M hz ≤ localKL M (k.comap z hz) := by
  rw [excess_formula]
  exact le_add_self

end

section

open StatisticalMechanics.PhaseDiagram.XY.Current (localKL)
variable {Z A B Q P : Type} [MeasurableSpace Z] [MeasurableSpace A]
    [MeasurableSpace B] [MeasurableSpace Q] [MeasurableSpace P]

variable [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace B] [Nonempty B]
    [StandardBorelSpace Q] [Nonempty Q] [StandardBorelSpace P] [Nonempty P]

omit [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace P] [Nonempty P] in
theorem pair_snd (μ : Measure Z) [IsFiniteMeasure μ]
    (k : Kernel Z A) (p : Kernel (Z × A) P) [IsMarkovKernel k] [IsMarkovKernel p] :
    (μ ⊗ₘ k ⊗ₘ p).map (Prod.map Prod.fst id) = μ ⊗ₘ (k ⊗ₖ p).snd := by
  rw [Kernel.snd_eq, Measure.compProd_map measurable_snd, ← Measure.compProd_assoc'
    (κ := k) (η := p), Measure.map_map (measurable_id.prodMap measurable_snd) (by fun_prop)]
  rfl

variable (M : Measure (View Z A B Q × P)) [IsFiniteMeasure M]

theorem excess_chain :
    excess (M.map (Prod.map keep id)) measurable_fst ≤
      excess M.fst.fst measurable_fst + excess M.fst measurable_right + excess M measurable_left := by
  let H := M.fst.fst.fst
  let μ := H.fst
  let k := H.condKernel
  let R := M.map (Prod.map left id)
  let p := R.condKernel
  have hk : H = μ ⊗ₘ k := (Measure.disintegrate H H.condKernel).symm
  have hr : R.fst = H := by
    unfold R H
    rw [fst_pair M measurable_left]
    exact (Measure.map_map measurable_fst measurable_fst).symm

  have hp : R = μ ⊗ₘ k ⊗ₘ p := by
    rw [← hk,← hr]
    exact (Measure.disintegrate R R.condKernel).symm
  have hμ : (M.map (Prod.map keep id)).fst.map Prod.fst = μ := by
    rw [fst_pair M measurable_keep, Measure.map_map measurable_fst measurable_keep,
      show Prod.fst ∘ (keep : View Z A B Q → Z × Q) = Prod.fst ∘ left from rfl,
      ← Measure.map_map measurable_fst measurable_left, ← fst_pair M measurable_left]
    exact congrArg Measure.fst hr
  rw [excess_eq _ measurable_fst (k ⊗ₖ p).snd]
  · exact chain M μ k (M.fst.fst.map (Prod.map Prod.fst id)).condKernel
      (M.fst.map (Prod.map right id)).condKernel p hk
  rw [hμ,← pair_snd,← hp]
  unfold R
  rw [Measure.map_map (measurable_fst.prodMap measurable_id) (measurable_keep.prodMap measurable_id),
    Measure.map_map (measurable_fst.prodMap measurable_id) (measurable_left.prodMap measurable_id)]
  rfl

end

section

open StatisticalMechanics.PhaseDiagram.XY.Current (localKL project_kernel)

variable {X Z Y W : Type} [MeasurableSpace X] [MeasurableSpace Z]
    [MeasurableSpace Y] [MeasurableSpace W]
    [StandardBorelSpace Y] [Nonempty Y]

variable {T U : Type} [MeasurableSpace T] [MeasurableSpace U]
    [StandardBorelSpace T] [Nonempty T]

def process (f : X × W → T) (p : (X × Y) × W) := (f (p.1.1,p.2),p.1.2)

omit [StandardBorelSpace Y] [Nonempty Y] [StandardBorelSpace T] [Nonempty T] in
@[fun_prop]
theorem measurable_process {f : X × W → T} (hf : Measurable f) :
    Measurable (process f : (X × Y) × W → T × Y) :=
  (hf.comp (measurable_fst.fst.prodMk measurable_snd)).prodMk measurable_fst.snd

variable (μ : Measure X) [IsFiniteMeasure μ] (ν : Measure W) [IsProbabilityMeasure ν]
    {f : X × W → T} {z : X → Z} {r : T → U} {g : U → Z}
    (hz : Measurable z) (hr : Measurable r) (hf : Measurable f) (hg : Measurable g)
    (h : ∀ p, g (r (f p)) = z p.1)

include hf h in
omit [StandardBorelSpace Y] [Nonempty Y] [StandardBorelSpace T] [Nonempty T] in
theorem process_reference (k : Kernel Z Y) [IsMarkovKernel k] :
    ((μ ⊗ₘ k.comap z hz).prod ν).map (process f) =
      (μ.prod ν).map f ⊗ₘ (k.comap g hg).comap r hr := by
  have e : (((k.comap g hg).comap r hr).comap f hf) =
      (k.comap z hz).comap Prod.fst measurable_fst := by
    exact Kernel.ext fun p => congrArg k (h p)

  have ht : (Kernel.const (X × Y) ν) = (Kernel.const X ν).comap Prod.fst measurable_fst := by
    exact Kernel.ext fun _ => rfl
  rw [← project_kernel (μ.prod ν) _ hf,e,← Measure.compProd_const,← Measure.compProd_const,
    ht,← switch_product,Measure.map_map (measurable_process hf) measurable_switch]
  rfl

variable (M : Measure (X × Y)) [IsFiniteMeasure M]

include hf hg h in
theorem process_le :
    excess ((M.prod ν).map (process f)) hr ≤ excess M hz := by
  let k := (M.map (Prod.map z id)).condKernel
  let N := M.fst ⊗ₘ k.comap z hz
  have he := klDiv_map_le (M.prod ν) (N.prod ν) (measurable_process hf)
  have hd : klDiv (M.prod ν) (N.prod ν) = klDiv M N := by
    rw [← Measure.compProd_const,← Measure.compProd_const,klDiv_compProd_left]
  rw [hd] at he
  have hu := process_reference M.fst ν hz hr hf hg h k
  change (N.prod ν).map (process f) = _ at hu
  rw [hu] at he
  exact (excess_min _ hr (k.comap g hg)).trans ((marginal_le _ _ _).trans he)

end

section

open StatisticalMechanics.PhaseDiagram.XY.Current (localKL project_kernel)

variable {X Z Y W : Type} [MeasurableSpace X] [MeasurableSpace Z]
    [MeasurableSpace Y] [MeasurableSpace W]
    [StandardBorelSpace Y] [Nonempty Y]

variable [StandardBorelSpace X] [Nonempty X] [StandardBorelSpace Z] [Nonempty Z]

theorem four (M : Measure ((Z × X) × Y)) [IsFiniteMeasure M]
    (ρ : Measure Z) (μ : Measure X) (ν : Measure Y)
    [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    klDiv M ((ρ.prod μ).prod ν) + klDiv M.fst.fst ρ =
      klDiv M.fst (ρ.prod μ) + klDiv (M.map (Prod.map Prod.fst id)) (ρ.prod ν) +
        excess M measurable_fst := by
  have ht : Kernel.const (Z × X) ν =
      (Kernel.const Z ν).comap Prod.fst measurable_fst := Kernel.ext fun _ => rfl
  have h₁ := split M (ρ.prod μ) (Kernel.const (Z × X) ν)
  have h₂ := split (M.map (Prod.map Prod.fst id)) ρ (Kernel.const Z ν)
  rw [Measure.compProd_const, ht, excess_formula] at h₁
  rw [Measure.compProd_const, fst_pair M measurable_fst] at h₂
  rw [h₁,h₂]
  change _ + klDiv (M.fst.map Prod.fst) ρ = _
  ac_rfl

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse
end
