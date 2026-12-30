module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard.Transfer.Change
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard.Transfer.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Transfer.Record

/-! Once the exterior wall is fixed, the conditional predictions
inside it coincide in both laws. Compare their white-panel costs
by changing the prior and then the distribution of the readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard.Transfer

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Length (Band)
open scoped Topology

open Finset NonGaussian
open Equator.Window
open Equator.Window.Ramp Equator.Window.Ramp.Budget.Trial
open Equator.Window.Ramp.Budget.Trial.Relay.Collar (Dominates)
open UniqueCFT.Entropy
open LayerBridge.Surface (InRegion)
open LayerBridge.Exterior (read)
open scoped ENNReal

variable {β : ℝ} {ν μ : Channel.State} {U V J W P Z : Finset Site} {M : ℝ}
    {D : Finset White.Tag} {A : Finset Magnetic.Tag}

open Magnetic (old labels)
open Recovery.Block.Transfer (record panel_inside)

def tilt (β : ℝ) (ν μ : Channel.State) (W : Finset Site) (p : Magnetic.Sample) :=
  Detect.Window.Ramp.Budget.actual β ν W p.1.1 / Detect.Window.Ramp.Budget.actual β μ W p.1.1

theorem tilt_pos (ν μ : Channel.State) (W : Finset Site) (p : Magnetic.Sample) :
    0 < tilt β ν μ W p := div_pos (Detect.Window.Ramp.Budget.positive ..) (Detect.Window.Ramp.Budget.positive ..)

theorem tilt_fill (ν μ : Channel.State) (h : Disjoint W P) (p : Magnetic.Sample)
    (y : Pattern 2 P) : tilt β ν μ W (Magnetic.fill P (p,y)) = tilt β ν μ W p := by
  have he : read W (Magnetic.fill P (p,y)).1.1 = read W p.1.1 := by
    funext i
    simp [LayerBridge.Exterior.read,Magnetic.fill,White.fill,fillRegion,disjoint_left.mp h i.property]
  simp only [tilt,Detect.Window.Ramp.Budget.actual,he]

theorem weight_change (hν : InRegion β U ν) (hμ : InRegion β U μ)
    (hw : W ⊆ U) (hn : neighborhood (U \ W) ⊆ U) (X : ℝ)
    (D : Finset White.Tag) (A : Finset Magnetic.Tag) (p : Magnetic.Sample) :
    Detect.Window.Ramp.Budget.Trial.Magnetic.weight β ν X U D A p = tilt β ν μ W p * Detect.Window.Ramp.Budget.Trial.Magnetic.weight β μ X U D A p := by
  rw [Detect.Window.Ramp.Budget.Trial.Magnetic.weight,Detect.Window.Ramp.Budget.Trial.Magnetic.weight,Detect.Window.Ramp.White.weight,Detect.Window.Ramp.White.weight,tilt,
    Detect.Window.Ramp.Shell.factor hν (Subset.refl U) hw hn,Detect.Window.Ramp.Shell.factor hμ (Subset.refl U) hw hn,
    ← mul_assoc (_ / _),← mul_assoc (_ / _),← mul_assoc (_ / _),
    div_mul_cancel₀ _ (Detect.Window.Ramp.Budget.positive ..).ne']

theorem density_change (hν : InRegion β U ν) (hμ : InRegion β U μ)
    (hw : W ⊆ U) (hn : neighborhood (U \ W) ⊆ U) (hj : W ⊆ J)
    (X : ℝ) (D : Finset White.Tag) (A : Finset Magnetic.Tag) (p : Magnetic.Sample) :
    Detect.Window.Ramp.Budget.Trial.Magnetic.density β ν X U J D A p = tilt β ν μ W p * Detect.Window.Ramp.Budget.Trial.Magnetic.density β μ X U J D A p := by
  have hd : Disjoint W (U \ J) :=
    disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 (hj h)
  rw [Detect.Window.Ramp.Budget.Trial.Magnetic.density,Detect.Window.Ramp.Budget.Trial.Magnetic.density,← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun y =>
    (weight_change hν hμ hw hn X D A _).trans
      (congrArg (· * _) (tilt_fill (β := β) ν μ hd p y)))

theorem posterior (hν : InRegion β U ν) (hμ : InRegion β U μ)
    (hw : W ⊆ U) (hn : neighborhood (U \ W) ⊆ U) (hj : W ⊆ J)
    (hp : Disjoint W P) (X : ℝ) (D : Finset White.Tag) (A : Finset Magnetic.Tag)
    (p : Magnetic.Sample) :
    Detect.Window.Ramp.Budget.Trial.Magnetic.nextDensity β ν X U J D A p P = Detect.Window.Ramp.Budget.Trial.Magnetic.nextDensity β μ X U J D A p P := by
  funext y
  rw [Detect.Window.Ramp.Budget.Trial.Magnetic.nextDensity,Detect.Window.Ramp.Budget.Trial.Magnetic.nextDensity,
    density_change hν hμ hw hn (hj.trans (show J ⊆ J ∪ P from subset_union_left)),
    density_change hν hμ hw hn hj,tilt_fill (β := β) ν μ hp,
    mul_div_mul_left _ _ (tilt_pos ..).ne']

theorem magnetic (X : ℝ) (hM : 0 ≤ M) (hν : InRegion β U ν)
    (hμ : InRegion β U μ) (hv : U ⊆ V) (h : Dominates ν μ V M)
    (hw : W ⊆ U) (hn : neighborhood (U \ W) ⊆ U) (hj : J ⊆ U)
    (hp : P ⊆ U \ (J ∪ W)) (hd : ∀ i ∈ D, i.1 ∈ U) (ha : ∀ k ∈ A, k.2.1 ⊆ U) :
    cmi (Magnetic.H ν X) (old (truth W)) (labels (White.labels J D) A) (old (truth P)) ≤
      M * cmi (Magnetic.H μ X) (old (truth W)) (labels (White.labels J D) A) (old (truth P)) := by
  have hν' := (hν U (Subset.refl U)).window
  have hμ' := (hμ U (Subset.refl U)).window
  obtain ⟨hi,he⟩ := price X hM hν' hμ' hv h hw hj hp hd ha
  have hh : Disjoint W P :=
    disjoint_left.mpr fun i hi hi' => (mem_sdiff.mp (hp hi')).2 (mem_union_right J hi)
  have ht (p) := posterior hν hμ hw hn (show W ⊆ J ∪ W from subset_union_right) hh X D A p
  refine (Change.bound X hν' hμ' hj hw hp hd ha ?_).trans ?_
  · simpa only [ht] using hi
  simpa only [ht] using he

variable {T : Finset Site} {Y : Panel}

theorem white (X : ℝ) (hM : 0 ≤ M)
    (hν : InRegion β (neighborhood T) ν) (hμ : InRegion β (neighborhood T) μ)
    (hv : neighborhood T ⊆ V) (h : Dominates ν μ V M)
    (hp : P ⊆ T) (hj : J ⊆ T) (hy : Y.support ⊆ T) :
    cmi (White.H ν X) (truth P) (truth J ∪ Y.read) (truth (neighborhood T \ T)) ≤
      M * cmi (White.H μ X) (truth P) (truth J ∪ Y.read) (truth (neighborhood T \ T)) := by
  have ht := subset_neighborhood T
  have hn : neighborhood (neighborhood T \ (neighborhood T \ T)) ⊆ neighborhood T := by
    rw [Finset.sdiff_sdiff_eq_self ht]
  have hp' : P \ J ⊆ neighborhood T \ (J ∪ (neighborhood T \ T)) := by
    intro i hi
    obtain ⟨hi,hj'⟩ := mem_sdiff.mp hi
    refine mem_sdiff.mpr ⟨ht (hp hi),fun hh => ?_⟩
    exact (mem_sdiff.mp ((mem_union.mp hh).resolve_left hj')).2 (hp hi)
  rw [← record ν,← record μ]
  exact magnetic X hM hν hμ hv h sdiff_subset hn (hj.trans ht) hp'
    (panel_inside (hy.trans ht)) (by simp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard.Transfer
end
