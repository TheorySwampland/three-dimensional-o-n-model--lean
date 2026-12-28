module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Family
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Dual.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Prediction.Average.Free

/-! Flatten any finite collection of two-axis white labels to its
independent real coordinates. Joining tables requires disjoint labels,
without a disjointness condition on the spins being reported. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge

noncomputable section

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram Finset
open StatisticalMechanics.FixedCenter.Five
open Ramp.White (Tag Sample On)
open Ramp (Panel)
open NonGaussian.Bridge.Prediction (observedSites)
open StatisticalMechanics.LayerBridge.Capacity (splice)
open Channel (Data)
variable {K L : Type} [Fintype K] [Fintype L]
    {Λ S : Finset Site} {X : ℝ} {D U : Finset Tag}
    {A : Channel ↥Λ K} {B : Channel ↥Λ L}

/-- A scalar channel whose coordinates run through precisely the
two axes of each member of a prescribed list of white labels. -/
structure Layout (A : Channel ↥Λ K) (X : ℝ) (D : Finset Tag) where
  index : K ≃ (↥D × Fin 2)
  value : ∀ σ : SpinConfiguration 2, ∀ i,
    A.signal (fun x => σ x.val) i =
      Ramp.White.signal X (index i).1.val σ (index i).2

def table (D : Finset Tag) (X : ℝ) (hd : ∀ j ∈ D, j.1 ∈ Λ) :
    Channel ↥Λ (↥D × Fin 2) :=
  Channel.paired (fun j : ↥D => (⟨j.val.1,hd _ j.property⟩ : ↥Λ))
    (fun j => Real.sqrt (j.val.2 / X))

def tags (P : Panel) : Finset Tag := P.support.image (fun x => (x,P.weight x))

theorem tags_read (P : Panel) : (tags P).image Sum.inr = P.read := by
  simp [tags,Panel.read,image_image,Function.comp_def]

def indexTags (P : Panel) : ↥P.support ≃ ↥(tags P) :=
  Equiv.ofBijective (fun x : ↥P.support =>
    (⟨(x.val,P.weight x.val),mem_image_of_mem (fun t => (t,P.weight t)) x.property⟩ : ↥(tags P))) (by
    constructor
    · intro x y h
      exact Subtype.ext (congrArg (fun j : ↥(tags P) => j.val.1) h)
    · rintro ⟨j,hj⟩
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
      exact ⟨⟨x,hx⟩,rfl⟩)

namespace Layout

def of_table (D : Finset Tag) (X : ℝ) (hd : ∀ j ∈ D, j.1 ∈ Λ) :
    Layout (table D X hd) X D where
  index := Equiv.refl _
  value _ _ := rfl

def of_panel (P : Panel) (X : ℝ) (hp : P.support ⊆ Λ) :
    Layout (panel P X hp) X (tags P) where
  index := Equiv.prodCongr (indexTags P) (Equiv.refl (Fin 2))
  value _ _ := rfl

variable (l : Layout A X D)

def join (u : Layout B X U) (h : Disjoint D U) :
    Layout (A.join B) X (D ∪ U) where
  index := (Equiv.sumCongr l.index u.index).trans
    ((Equiv.sumProdDistrib _ _ _).symm.trans (Equiv.prodCongr
      (Equiv.Finset.union D U h) (Equiv.refl (Fin 2))))
  value σ i := by
    cases i with
    | inl i => exact l.value σ i
    | inr i => exact u.value σ i

def read (z : Tag → Ramp.Channel.Vector) (i : K) :=
  z (l.index i).1.val (l.index i).2

def project (p : Sample) : Data ↥Λ K :=
  (fun x => p.1 x.val, l.read p.2)

def write (p : Data ↥Λ K) : Sample :=
  (fillRegion Λ XY.aligned p.1,
    fun j k => if h : j ∈ D then p.2 (l.index.symm (⟨j,h⟩,k)) else 0)

theorem read_meas : Measurable l.read :=
  Measurable.of_eval fun i =>
    (measurable_pi_apply (l.index i).2).comp (measurable_pi_apply (l.index i).1.val)

theorem project_meas : Measurable l.project :=
  (Measurable.of_eval fun x : ↥Λ => (measurable_pi_apply x.val).comp measurable_fst).prodMk
    (l.read_meas.comp measurable_snd)

theorem write_meas : Measurable l.write := by
  refine ((continuous_fill Λ XY.aligned).measurable.comp measurable_fst).prodMk
    (Measurable.of_eval fun j => Measurable.of_eval fun k => ?_)
  by_cases h : j ∈ D
  · simp only [dite_eq_left h]
    exact
      ((measurable_pi_apply (l.index.symm (⟨j,h⟩,k))).comp
        (measurable_snd : Measurable (Prod.snd : Data ↥Λ K → K → ℝ)))
  simp only [dite_eq_right h]
  exact measurable_const

theorem project_write (p : Data ↥Λ K) : l.project (l.write p) = p := by
  refine Prod.ext (funext fun x => ?_) (funext fun i => ?_)
  · simp [project,write,fillRegion]
  simp [project,read,write]

theorem write_project {F : Sample → ℝ} (hs : S ⊆ Λ) (hf : On S D F) (p : Sample) :
    F (l.write (l.project p)) = F p := by
  refine hf _ _ (fun i hi => ?_) (fun j hj => ?_)
  · simp [write,project,fillRegion,hs hi]
  funext k
  simp [write,project,read,hj]

theorem project_record (p : Sample) :
    l.project (Ramp.White.record X p) =
      ((l.project p).1, A.signal (l.project p).1 + (l.project p).2) :=
  Prod.ext rfl (funext fun i => congrArg (· + l.read p.2 i) (l.value p.1 i).symm)

theorem read_preserving : MeasurePreserving l.read Ramp.White.noise (Heat.noise K) := by
  let f := fun z : ↥D → Ramp.Channel.Vector => fun i : K => z (l.index i).1 (l.index i).2
  have hr : MeasurePreserving (fun z : Tag → Ramp.Channel.Vector => fun j : ↥D => z j.val)
      Ramp.White.noise (Measure.pi fun _ : ↥D => Heat.noise (Fin 2)) :=
    ⟨Measurable.of_eval fun j => measurable_pi_apply j.val,
      Measure.infinitePi_map_restrict (fun _ : Tag => Heat.noise (Fin 2))⟩
  have hf : Measurable f := Measurable.of_eval fun i =>
    (measurable_pi_apply (l.index i).2).comp (measurable_pi_apply (l.index i).1)
  refine MeasurePreserving.comp (show MeasurePreserving f _ _ from ⟨hf, ?_⟩) hr
  refine (Measure.pi_eq fun s hs => ?_).symm
  let V := fun j : ↥D => Set.pi Set.univ (fun k => s (l.index.symm (j,k)))
  have he : f ⁻¹' Set.pi Set.univ s = Set.pi Set.univ V := by
    ext z
    simp only [f,V,Set.mem_preimage,Set.mem_pi,Set.mem_univ,forall_const]
    constructor
    · intro h j k
      simpa only [Equiv.apply_symm_apply] using h (l.index.symm (j,k))
    · intro h i
      simpa only [Prod.mk.eta,Equiv.symm_apply_apply] using h (l.index i).1 (l.index i).2
  rw [Measure.map_apply hf (.univ_pi hs),he,Measure.pi_pi]
  simp only [V,Heat.noise,Measure.pi_pi]
  rw [← Fintype.prod_prod_type']
  exact l.index.symm.prod_comp (fun i => ProbabilityTheory.gaussianReal 0 1 (s i))

theorem base_preserving :
    MeasurePreserving l.project Ramp.White.base ((LeeYang.prior ↥Λ 2).prod (Heat.noise K)) := by
  have hs : MeasurePreserving (fun σ : SpinConfiguration 2 => fun i : ↥Λ => σ i.val)
      Ramp.White.spins (LeeYang.prior ↥Λ 2) :=
    ⟨Measurable.of_eval fun i => measurable_pi_apply i.val,
      Measure.infinitePi_map_restrict (fun _ : Site => sphereLaw 2)⟩
  exact hs.prod l.read_preserving

theorem project_join (u : Layout B X U) (h : Disjoint D U) (p : Sample) :
    (l.join u h).project p = ((l.project p).1,Sum.elim (l.project p).2 (u.project p).2) := by
  refine Prod.ext rfl (funext fun i => ?_)
  cases i <;> rfl

theorem project_eq {p q : Sample} (hs : ∀ j ∈ D, p.2 j = q.2 j) :
    (l.project p).2 = (l.project q).2 := by
  funext i
  exact congrFun (hs _ (l.index i).1.property) _

theorem write_eq {p q : Data ↥Λ K} (h : p.2 = q.2) (j) (_hj : j ∈ D) :
    (l.write p).2 j = (l.write q).2 j := by
  simp only [write,h]

end Layout

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge
