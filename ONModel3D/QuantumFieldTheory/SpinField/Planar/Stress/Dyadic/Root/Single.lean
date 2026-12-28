module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Root.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Cost

/-! Freeze the phase and Haar orientation of a single mesh. Its
original and enlarged tables then share all marks and all noise
coordinates on the retained region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

open NonGaussian

namespace Nets

variable (N : Nets) (W : Grid.Window) {ν : Grid.Law} {L E : ℝ}

/-- The only remaining design parameter is the stationary height field. -/
def fixed (ν : Grid.Law) (b : Bool) (L : ℝ) (x : Point 2) (g : SpinGroup 3)
    (η : Height.Label) : Grid.Table (Grid.Net.Index N.k L) :=
  N.singleTable W ν b L (x,g,η)

theorem measurable_fixed (ν : Grid.Law) (b : Bool) (L : ℝ) (x : Point 2) (g : SpinGroup 3) :
    Grid.MeasurablePlan L (N.fixed W ν b L x g) :=
  (Grid.Net.measurable_table W ν (Grid.heights N.k N.D) N.k (N.length b) L).comp
    (g := fun η : Height.Label => (x,g,η))
    (measurable_const.prodMk (measurable_const.prodMk measurable_id))

def SingleBudget (ν : Grid.Law) (b : Bool) (L E : ℝ) : Prop :=
  ∃ h : L ≤ N.depth b, ∀ (x : Point 2) (g : SpinGroup 3) (n : ℕ), n = 2 ∨ n = 3 →
    let T := N.fixed W ν b (N.depth b) x g
    let U := N.fixed W ν b L x g
    Trim.MeanClose Height.law.toMeasure T U (Grid.Net.includeIndex N.k h) ν L n E ∧
      Trim.MeanTail Height.law.toMeasure T ν (N.depth b) L n E

def singlePrice (k : ℕ) (W : Grid.Window) (L M E : ℝ) : ℝ :=
  Trim.rootPrice (Grid.Net.Index k M) (Grid.Net.Index k L)
    (Signal.rate (Grid.Net.variancePrice W k)) (max 2 (Grid.Net.variancePrice W k))
    L M E E

theorem fixed_cost (hν : IsFreeBoundaryState betaChi ν) (p : Part) (b : Bool) (hL : 1 ≤ L)
    (h : N.SingleBudget W ν b L E) (x : Point 2) (g : SpinGroup 3) :
    (∫ η, N.clipCost W ν p b L (x,g,η) ∂Height.law.toMeasure) ≤
      singlePrice N.k W L (N.depth b) E := by
  obtain ⟨hle,h⟩ := h
  have hr (η : Height.Label) := Grid.Net.regular_table W (Grid.heights N.k N.D)
    hν N.hk (N.length_four b) (N.depth b) (x,g,η)
  have ht (η : Height.Label) :
      Trim (N.fixed W ν b (N.depth b) x g η) (N.fixed W ν b L x g η)
        (Grid.Net.includeIndex N.k hle) L :=
    (Grid.Net.trim_table W ν (Grid.heights N.k N.D) N.hk (N.length_four b)
      hL hle (x,g,η)).mono (by linarith)
  obtain ⟨hs₂,hl₂⟩ := h x g 2 (Or.inl rfl)
  obtain ⟨hs₃,hl₃⟩ := h x g 3 (Or.inr rfl)
  exact Trim.root_mean_of_tail Height.law.toMeasure p ht (N.measurable_fixed W ν b _ x g)
    (N.measurable_fixed W ν b _ x g)
    (Signal.rate_pos (Grid.Net.variancePrice W N.k))
    ((by norm_num : (1:ℝ) ≤ 2).trans (le_max_left _ _))
    (fun η => (hr η).signal ν (Or.inl rfl)) (fun η => (hr η).velocity)
    (fun η => (hr η).center) hL hle hs₂ hs₃ hl₂ hl₃

theorem public_cost (hν : IsFreeBoundaryState betaChi ν) (p : Part) (b : Bool) (hL : 1 ≤ L)
    (h : N.SingleBudget W ν b L E) :
    (∫ ω, N.clipCost W ν p b L ω ∂N.publicLaw.toMeasure) ≤
      singlePrice N.k W L (N.depth b) E := by
  have : SFinite Height.law.toMeasure := @instSFiniteOfSigmaFinite _ _ _ inferInstance
  have : SFinite ((uniformGroup 3).toMeasure.prod Height.law.toMeasure) :=
    @instSFiniteOfSigmaFinite _ _ _ inferInstance
  let F : Point 2 × SpinGroup 3 × Height.Label → ℝ := N.clipCost W ν p b L
  let C := singlePrice N.k W L (N.depth b) E
  have hi : Integrable F (offsetLaw.toMeasure.prod
      ((uniformGroup 3).toMeasure.prod Height.law.toMeasure)) :=
    N.clipCost_integrable W hν p b hL
  change (∫ ω, F ω ∂offsetLaw.toMeasure.prod
    ((uniformGroup 3).toMeasure.prod Height.law.toMeasure)) ≤ C
  rw [integral_prod _ hi]
  refine (integral_mono_ae hi.integral_prod_left (integrable_const C) ?_).trans_eq
    (by rw [integral_const,probReal_univ,one_smul])
  filter_upwards [hi.prod_right_ae] with x hx
  rw [integral_prod _ hx]
  refine (integral_mono hx.integral_prod_left (integrable_const C)
    (fun g => N.fixed_cost W hν p b hL h x g)).trans_eq ?_
  rw [integral_const,probReal_univ,one_smul]

end Nets

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root
end
