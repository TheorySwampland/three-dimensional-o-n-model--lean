module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.Dual.Readout
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.True
import Mathlib.Probability.Independence.InfinitePi

/-!
# Recording a finite panel

Each occupied site appears once in a panel and supplies two real
Gaussian coordinates. The restriction of the infinite product is
the finite noise law used for the observed information.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse.Register

open MeasureTheory InformationTheory ProbabilityTheory Filter StatisticalMechanics
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open Critical NonGaussian Scaling.Equator.Window.Ramp
open scoped ENNReal Classical

open StatisticalMechanics.FixedCenter.Five

section

variable (Y : Panel) (S U V : Finset Site)

def entries : Finset White.Tag := Y.support.image fun x => (x,Y.weight x)

def label (u : ↥Y.support) : White.Tag := (u.val,Y.weight u.val)

theorem label_injective : Function.Injective (label Y) :=
  fun _ _ h => Subtype.ext (congrArg Prod.fst h)

def pack (z : White.Tag → Channel.Vector) (u : ↥Y.support × Fin 2) : ℝ :=
  z (label Y u.1) u.2

def unpack (z : ↥Y.support × Fin 2 → ℝ) (j : White.Tag) : Channel.Vector :=
  if hj : j.1 ∈ Y.support then fun i => z (⟨j.1,hj⟩,i) else 0

theorem measurable_pack : Measurable (pack Y) :=
  Measurable.of_eval fun u => (measurable_pi_apply u.2).comp (measurable_pi_apply (label Y u.1))

theorem measurable_unpack : Measurable (unpack Y) := by
  refine Measurable.of_eval fun j => ?_
  by_cases hj : j.1 ∈ Y.support
  · simp only [unpack,dite_eq_left hj]
    exact Measurable.of_eval fun _ => measurable_pi_apply _
  simp only [unpack,dite_eq_right hj]
  exact measurable_const

theorem pack_preserving : MeasurePreserving (pack Y) White.noise (Grid.noise ↥Y.support) := by
  let π := Measure.pi fun _ : ↥Y.support => Heat.noise (Fin 2)
  have hp : MeasurePreserving (fun z : White.Tag → Channel.Vector =>
      fun j => z (label Y j)) White.noise π := by
    refine ⟨Measurable.of_eval fun _ => measurable_pi_apply _,?_⟩
    have h := Measure.map_infinitePi_infinitePi_of_inj
      (P := fun _ : White.Tag => Heat.noise (Fin 2)) (label_injective Y)
    rw [Measure.infinitePi_eq_pi (ι := ↥Y.support)] at h
    exact h
  have hc : MeasurePreserving (MeasurableEquiv.curry ↥Y.support (Fin 2) ℝ)
      (Grid.noise ↥Y.support) π := by
    refine ⟨(MeasurableEquiv.curry _ _ _).measurable,?_⟩
    have h := Measure.infinitePi_map_curry
      (fun (_ : ↥Y.support) (_ : Fin 2) => gaussianReal 0 1)
    simp only [Measure.infinitePi_eq_pi] at h
    exact h
  exact (hc.symm _).comp hp

def common : Readout S (entries Y) (Pattern 2 S × (↥Y.support × Fin 2 → ℝ)) where
  take p := (read S p.1,pack Y p.2)
  put z := (fillRegion S (exterior 0) z.1,unpack Y z.2)
  measured := ((continuous_read S).measurable.comp measurable_fst).prodMk
    ((measurable_pack Y).comp measurable_snd)
  restored := ((continuous_fill S (exterior 0)).measurable.comp measurable_fst).prodMk
    ((measurable_unpack Y).comp measurable_snd)
  on p p' h h' := by
    refine Prod.ext (funext fun i => h i i.property) (funext fun u => ?_)
    exact congrFun (h' (label Y u.1) (Finset.mem_image.mpr ⟨u.1,u.1.property,rfl⟩)) u.2
  spin p i hi := by simp [fillRegion,LayerBridge.Exterior.read,hi]
  noise p i hi := by
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hi
    funext a
    simp [unpack,pack,hu,label]

def signal (X : ℝ) (u : ↥Y.support × Fin 2) : Observable :=
  fun σ => White.signal X (label Y u.1) σ u.2

theorem measurable_signal (X : ℝ) (u : ↥Y.support × Fin 2) :
    Measurable (signal Y X u) :=
  (measurable_pi_apply u.2).comp (White.continuous_signal X (label Y u.1)).measurable

theorem full (μ : Grid.Law) (X : ℝ) :
    (White.law μ X).map (((common Y S).add V).add U).take =
      (μ.toMeasure.prod (Grid.noise ↥Y.support)).map (capture S U V (signal Y X)) := by
  have hp := (MeasurePreserving.id μ.toMeasure).prod (pack_preserving Y)
  rw [White.law, Measure.map_map (((common Y S).add V).add U).measured
    (White.measurable_record X), ← hp.map_eq, Measure.map_map
    (measurable_capture S U V (measurable_signal Y X)) hp.measurable]
  rfl

end

open UniqueCFT.Entropy

variable (Y : Panel) (μ : Grid.Law) (X : ℝ) (S U V : Finset Site)

def expense (J : Finset Site) : ℝ :=
  Dual.cost White.same White.base (White.law μ X) (White.labels J (entries Y))

theorem labels : truth S ∪ Y.read = White.labels S (entries Y) := by
  simp only [White.labels,entries,Finset.image_image,Panel.read,Function.comp_def]

private theorem entropy :
    White.H μ X (White.labels S (entries Y)) =
      (∑ i ∈ Y.read, White.charge μ X i) - expense Y μ X S := by
  have hd : Disjoint (truth S) Y.read := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hy
    cases hj
  have hz : ∑ i ∈ truth S, White.charge μ X i = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    obtain ⟨_,_,rfl⟩ := Finset.mem_image.mp hi
    rfl
  rw [← labels,White.H,Finset.sum_union hd,hz,zero_add]
  unfold expense
  rw [labels]

theorem cost_formula :
    cmi (White.H μ X) (truth U) (truth S ∪ Y.read) (truth V) =
      expense Y μ X (S ∪ V ∪ U) + expense Y μ X S -
        expense Y μ X (S ∪ V) - expense Y μ X (S ∪ U) := by
  have h₁ : truth U ∪ (truth S ∪ Y.read) = White.labels (S ∪ U) (entries Y) := by
    rw [← labels,truth_union]
    ac_rfl
  have h₂ : (truth S ∪ Y.read) ∪ truth V = White.labels (S ∪ V) (entries Y) := by
    rw [← labels,truth_union]
    ac_rfl
  have h₃ : truth U ∪ (truth S ∪ Y.read) ∪ truth V =
      White.labels (S ∪ V ∪ U) (entries Y) := by
    rw [← labels,truth_union,truth_union]
    ac_rfl
  rw [cmi,h₃,h₁,h₂,labels]
  simp only [entropy]
  ring

theorem trim_cost :
    cmi (White.H μ X) (truth (U \ S)) (truth S ∪ Y.read) (truth (V \ S)) =
      cmi (White.H μ X) (truth U) (truth S ∪ Y.read) (truth V) := by
  have ht (A : Finset Site) : S ∪ (A \ S) = S ∪ A := by
    ext i
    simp only [Finset.mem_union,Finset.mem_sdiff]
    tauto
  have h₁ : S ∪ (V \ S) ∪ (U \ S) = S ∪ V ∪ U := by
    ext i
    simp only [Finset.mem_union,Finset.mem_sdiff]
    tauto
  rw [cost_formula,cost_formula,h₁,ht V,ht U]

theorem recover {a b c d : ℝ} {e : ℝ≥0∞}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : ENNReal.ofReal a + ENNReal.ofReal b =
      ENNReal.ofReal c + ENNReal.ofReal d + e) :
    e = ENNReal.ofReal (a+b-c-d) := by
  have he : e ≠ ⊤ := by
    intro ht
    rw [ht, add_top] at h
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,ENNReal.ofReal_ne_top⟩ h
  have h' := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_add
      (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,ENNReal.ofReal_ne_top⟩) he,
    ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal ha,ENNReal.toReal_ofReal hb,
    ENNReal.toReal_ofReal hc,ENNReal.toReal_ofReal hd] at h'
  rw [h',show c + d + e.toReal - c - d = e.toReal by ring,ENNReal.ofReal_toReal he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse.Register
end
