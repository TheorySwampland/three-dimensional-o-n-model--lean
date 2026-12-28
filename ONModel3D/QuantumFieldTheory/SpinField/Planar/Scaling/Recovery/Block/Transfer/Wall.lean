module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Split

/-! Given the spins of the separating wall, the two priors differ only by
a factor known from the record. This factor cancels in every posterior density. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Transfer

open MeasureTheory Finset StatisticalMechanics
open NonGaussian (betaChi)
open Scaling.Equator.Window
open Ramp Ramp.Budget.Trial
open LayerBridge.Surface (InRegion)
open LayerBridge.Exterior (read)

variable {ν μ : Channel.State} {U J W P : Finset Site}
    {D : Finset White.Tag} {A : Finset Magnetic.Tag}

def tilt (ν μ : Channel.State) (W : Finset Site) (p : Magnetic.Sample) :=
  Budget.actual ν W p.1.1 / Budget.actual μ W p.1.1

theorem tilt_pos (ν μ : Channel.State) (W : Finset Site) (p : Magnetic.Sample) :
    0 < tilt ν μ W p := div_pos (Budget.positive ..) (Budget.positive ..)

theorem tilt_fill (ν μ : Channel.State) (h : Disjoint W P) (p : Magnetic.Sample)
    (y : Pattern 2 P) : tilt ν μ W (Magnetic.fill P (p,y)) = tilt ν μ W p := by
  have he : read W (Magnetic.fill P (p,y)).1.1 = read W p.1.1 := by
    funext i
    simp [LayerBridge.Exterior.read,Magnetic.fill,White.fill,fillRegion,disjoint_left.mp h i.property]
  simp only [tilt,Budget.actual,he]

theorem weight_change (hν : InRegion betaChi U ν) (hμ : InRegion betaChi U μ)
    (hw : W ⊆ U) (hn : neighborhood (U \ W) ⊆ U) (X : ℝ)
    (D : Finset White.Tag) (A : Finset Magnetic.Tag) (p : Magnetic.Sample) :
    Magnetic.weight ν X U D A p = tilt ν μ W p * Magnetic.weight μ X U D A p := by
  rw [Magnetic.weight,Magnetic.weight,White.weight,White.weight,tilt,
    Shell.factor hν (Subset.refl U) hw hn,Shell.factor hμ (Subset.refl U) hw hn,
    ← mul_assoc (_ / _),← mul_assoc (_ / _),← mul_assoc (_ / _),
    div_mul_cancel₀ _ (Budget.positive ..).ne']

theorem density_change (hν : InRegion betaChi U ν) (hμ : InRegion betaChi U μ)
    (hw : W ⊆ U) (hn : neighborhood (U \ W) ⊆ U) (hj : W ⊆ J)
    (X : ℝ) (D : Finset White.Tag) (A : Finset Magnetic.Tag) (p : Magnetic.Sample) :
    Magnetic.density ν X U J D A p = tilt ν μ W p * Magnetic.density μ X U J D A p := by
  have hd : Disjoint W (U \ J) :=
    disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 (hj h)
  rw [Magnetic.density,Magnetic.density,← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun y =>
    (weight_change hν hμ hw hn X D A _).trans
      (congrArg (· * _) (tilt_fill ν μ hd p y)))

theorem posterior (hν : InRegion betaChi U ν) (hμ : InRegion betaChi U μ)
    (hw : W ⊆ U) (hn : neighborhood (U \ W) ⊆ U) (hj : W ⊆ J)
    (hp : Disjoint W P) (X : ℝ) (D : Finset White.Tag) (A : Finset Magnetic.Tag)
    (p : Magnetic.Sample) :
    Magnetic.nextDensity ν X U J D A p P = Magnetic.nextDensity μ X U J D A p P := by
  funext y
  rw [Magnetic.nextDensity,Magnetic.nextDensity,
    density_change hν hμ hw hn (hj.trans (show J ⊆ J ∪ P from subset_union_left)),
    density_change hν hμ hw hn hj,tilt_fill ν μ hp,
    mul_div_mul_left _ _ (tilt_pos ..).ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Transfer
end
