module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Fisher.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Height
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Measurable.Overlap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Pulse.Panel

/-! # The prefix price for the sampled grid

The same height integral applies to each prefix and to its actual
continuation at every candidate position and exit level. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid

open MeasureTheory Finset StatisticalMechanics UniqueCFT.Entropy
open NonGaussian (betaChi boxSum)
open Budget.Trial
open Scale (precision precision_pos)

variable {ν μ : Channel.State} {R : ℕ} {N X : ℝ} {U V P W : Finset Site} {D : Finset Label}
    (t : Grid ν R N)

def fisherCost (μ : Channel.State) (X : ℝ) (P W : Finset Site) (D : Finset Label)
    (A : Finset Magnetic.Tag) :=
  ∫ s in Set.Icc (0:ℝ) 1, cmi (Magnetic.H μ X) (Magnetic.old (truth P))
    (Magnetic.old (D ∪ (t.panel W s).read)) (Magnetic.fresh A)

theorem fisherCost_empty (μ : Channel.State) (X : ℝ) (P W : Finset Site) (D : Finset Label) :
    t.fisherCost μ X P W D ∅ = 0 := Pulse.panel_empty μ X P D (t.panel W)

theorem fisher_integrable (X : ℝ) (hμ : ResamplesWindow betaChi V μ)
    (hp : P ⊆ V) (hw : W ⊆ V) (hd : sites D ⊆ V) (A : Finset Magnetic.Tag)
    (ha : Inside W A) :
    IntegrableOn (fun s => cmi (Magnetic.H μ X) (Magnetic.old (truth P))
      (Magnetic.old (D ∪ (t.panel W s).read)) (Magnetic.fresh A)) (Set.Icc (0:ℝ) 1) :=
  Measurable.integrable_growth hμ X (precision t.α ν R t.r) hp hd hw
    (fun j hj => (ha j hj).trans hw)

def fisherPrice (U : Finset Site) (hx : 0 < X) (hc : X ≤ boxSum ν R)
    (hμ : ResamplesWindow betaChi V μ)
    (hp : P ⊆ V) (hw : W ⊆ V) (hd : sites D ⊆ V) (hpw : Disjoint P W)
    (hm : ∀ j : Magnetic.Tag, j.2.1 ⊆ W → ∀ k, Pulse.error μ j k ≤ Pulse.error ν j k)
    (hcover : ∀ ω : t.Ω U, ∀ b : ↥(t.B U), ∀ i : ℕ, i < t.f → (t.tag U ω b i).2.1 ⊆ W) :
    t.MagneticPrice U W (t.fisherCost μ X P W D) (Pulse.allowance t.C (Pulse.order t.σ) / N^4)
      (12 * cmi (Shell.H μ X V) (truth P) D (truth W)) := by
  have ha := precision_pos t.resolution.growth.free t.α t.resolution.inner t.outer
  have hi : 0 ≤ cmi (Shell.H μ X V) (truth P) D (truth W) :=
    (Shell.submodular hμ X).cmi_nonneg_of_disjoint (truth_disjoint hpw)
  have hb (L) (hL : Inside W L) := Fisher.bound (A := L) hx hc ha hμ hp hw hd hpw hL
  exact Pulse.panel t U hμ X hp D hd (t.panel W) (fun _ _ => hw) hw hm
    (mul_nonneg (by norm_num) hi) hcover (t.fisher_integrable X hμ hp hw hd)
    (fun L hL => (hb L hL).1) (fun L hL => (hb L hL).2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid
end
