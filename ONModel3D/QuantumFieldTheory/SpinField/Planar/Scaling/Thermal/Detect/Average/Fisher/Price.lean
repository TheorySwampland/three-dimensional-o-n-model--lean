module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Fisher.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Fisher.Increment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Fisher.Mask
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Fisher.Energy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Measure.Overlap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Pulse.Height
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Precision
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Resolution
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Extension
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Posterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Fisher.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Local

/-! The cost of a thermal grid and the information increment of a fresh panel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Grid

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Plan Scaling.Equator.Window.Ramp.Budget.Plan.Grid

section

variable {β : ℝ}

open MeasureTheory Finset StatisticalMechanics UniqueCFT.Entropy
open NonGaussian (boxSum)
open Budget.Trial

variable {ν μ : Channel.State} {R : ℕ} {N X : ℝ} {U V P W : Finset Site} {D : Finset Label}
    (t : Grid β ν R N)

def fisherCost (μ : Channel.State) (X : ℝ) (P W : Finset Site) (D : Finset Label)
    (A : Finset Magnetic.Tag) :=
  ∫ s in Set.Icc (0:ℝ) 1, cmi (Magnetic.H μ X) (Magnetic.old (truth P))
    (Magnetic.old (D ∪ (t.panel W s).read)) (Magnetic.fresh A)

theorem fisher_integrable (X : ℝ) (hμ : ResamplesWindow β V μ)
    (hp : P ⊆ V) (hw : W ⊆ V) (hd : sites D ⊆ V) (A : Finset Magnetic.Tag)
    (ha : Inside W A) :
    IntegrableOn (fun s => cmi (Magnetic.H μ X) (Magnetic.old (truth P))
      (Magnetic.old (D ∪ (t.panel W s).read)) (Magnetic.fresh A)) (Set.Icc (0:ℝ) 1) :=
  Measurable.integrable_growth hμ X (Scale.precision t.α ν R t.r) hp hd hw
    (fun j hj => (ha j hj).trans hw)

def fisherPrice (U : Finset Site) (hx : 0 < X) (hc : X ≤ NonGaussian.boxSum ν R)
    (hμ : ResamplesWindow β V μ)
    (hp : P ⊆ V) (hw : W ⊆ V) (hd : sites D ⊆ V) (hpw : Disjoint P W)
    (hm : ∀ j : Magnetic.Tag, j.2.1 ⊆ W → ∀ k, Pulse.error μ j k ≤ Pulse.error ν j k)
    (hcover : ∀ ω : t.Ω U, ∀ b : ↥(t.B U), ∀ i : ℕ, i < t.f → (t.tag U ω b i).2.1 ⊆ W) :
    t.MagneticPrice U W (t.fisherCost μ X P W D) (Pulse.allowance t.C (Pulse.order t.σ) / N^4)
      (12 * cmi (Shell.H μ X V) (truth P) D (truth W)) := by
  have ha := Scale.precision_pos t.resolution.growth.free t.α t.resolution.inner t.outer
  have hi : 0 ≤ cmi (Shell.H μ X V) (truth P) D (truth W) :=
    (Shell.submodular hμ X).cmi_nonneg_of_disjoint (truth_disjoint hpw)
  have hb (L) (hL : Inside W L) := Fisher.bound (A := L) hx hc ha hμ hp hw hd hpw hL
  exact Pulse.panel t U hμ X hp D hd (t.panel W) (fun _ _ => hw) hw hm
    (mul_nonneg (by norm_num) hi) hcover (t.fisher_integrable X hμ hp hw hd)
    (fun L hL => (hb L hL).1) (fun L hL => (hb L hL).2)

end
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Grid
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Fisher

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Plan Scaling.Equator.Window.Ramp.Budget.Plan.Fisher

section

variable {β : ℝ}

open MeasureTheory Finset StatisticalMechanics StatisticalMechanics.FixedCenter.Five
open UniqueCFT.Entropy (cmi)

open Budget.Trial Budget.Trial.Magnetic
open Stress.Fixed.Construction.Posterior.Precision
open Shell.Fisher (increment curve delta)

variable {K E : Type} [Fintype K] [MeasurableSpace E]

variable {ν : Channel.State} {U J P : Finset Site} {D : Finset White.Tag} {A : Finset Tag}
    (X : ℝ) (Y : Panel)

theorem cmi_increment (hν : ResamplesWindow β U ν) (hj : J ⊆ U) (hp : P ⊆ U)
    (hd : ∀ j ∈ D, j.1 ∈ U) (ha : ∀ j ∈ A, j.2.1 ⊆ U)
    (hy : Y.support ⊆ U) (he : Disjoint D Y.read.toRight) :
    let f := fun p => Shell.Fisher.increment (Trial.Magnetic.state β ν X U J D A p) (Trial.Magnetic.angleLaw β ν X U J D A p (P \ J))
      (Trial.Magnetic.refined β ν X U J D A p (P \ J)) (input X Y) 0 1
    Integrable f (Magnetic.law ν X A) ∧
      cmi (localH ν X U) (old (truth P)) (labels (White.labels J D) A) (old Y.read) =
        ∫ p, f p ∂Magnetic.law ν X A := by
  let Q := P \ J
  have hq : Q ⊆ U := sdiff_subset.trans hp
  have hv := union_subset hj hq
  obtain ⟨hm,hi,_⟩ := energy_data X Y hν hv hd ha hy he
  have hn := (energy_data X Y hν hj hd ha hy he).2.1
  obtain ⟨hr,ht⟩ := Shell.Fisher.read_integral X hν hj hq hd ha hm
    (energy_on ν X Y hv hd ha hy he) hi
  have hu (p : Magnetic.Sample) :=
    increment_endpoint (Trial.Magnetic.state β ν X U J D A p) (Trial.Magnetic.angleLaw β ν X U J D A p (P \ J))
      (Trial.Magnetic.refined β ν X U J D A p (P \ J)) (Trial.Magnetic.refined_measurable ..) (continuous_input X Y)
  dsimp only
  simp_rw [hu]
  refine ⟨hr.sub hn, ?_⟩
  refine (cmi_energy X Y hν hj hp hd ha hy he).trans ((Eq.trans ?_ (integral_sub hr hn).symm))
  rw [ht, show J ∪ Q = J ∪ P by exact union_sdiff_self_eq_union]

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Fisher
end
