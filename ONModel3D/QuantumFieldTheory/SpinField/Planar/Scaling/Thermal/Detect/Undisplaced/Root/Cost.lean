module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Single
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Grid.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Grid.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Grid.Channel

/-! The cost of clipping one table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root

open Stress Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh Stress.Fixed.Construction.Mesh.Root

section

variable {β : ℝ}

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

namespace Trim
open Stress.Fixed.Construction.Mesh.Root.Trim

open NonGaussian

variable {ν : Grid.Law}

variable {Ω : Type} [MeasurableSpace Ω] {π : Measure Ω} [IsProbabilityMeasure π]
    {X Y : Ω → Observable}

theorem plan_integrable {P : Grid.Plan} {a B D M : ℝ} {r : ℕ}
    (h : (Grid.Plan.Valid β P) ν M a B D r) (ha : 0 < a) (hB : 1 ≤ B) (hM : 1 ≤ M) (p : Part) :
    Integrable (fun x : P.Ω × SpinConfiguration 2 => Grid.root ν M p (P.data x.1) x.2)
      (P.law.toMeasure.prod ν.toMeasure) := by
  obtain ⟨L,hL⟩ := h.bounded
  refine Integrable.of_bound (h.measurable.root ν p).aestronglyMeasurable
    (Grid.cost a B M P.I (L ^ 12)) ?_
  filter_upwards with x
  rw [Real.norm_eq_abs]
  exact (h.regular x.1).root_le ha hB hM (hL x.1) p x.2

end Trim

end

section

variable {β : ℝ}

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

open NonGaussian

namespace Nets
open Stress.Fixed.Construction.Mesh.Root.Nets

variable (N : Nets) (W : Grid.Window) {ν : Grid.Law}
    {L a D q M : ℝ}

theorem singleRoot_integrable (hν : Row β ν) (p : Part)
    (b : Bool) (hL : 1 ≤ L) :
    Integrable (fun x : N.Public × SpinConfiguration 2 => N.singleRoot W ν p b L x.1 x.2)
      (N.publicLaw.toMeasure.prod ν.toMeasure) :=
  Trim.plan_integrable
    (Grid.Net.valid_plan W (Grid.heights N.k N.D) hν N.hk (N.length_four b) hL)
    (Signal.rate_pos _) ((by norm_num : (1:ℝ) ≤ 2).trans (le_max_left _ _)) hL p

theorem clipCost_integrable (hν : Row β ν) (p : Part)
    (b : Bool) (hL : 1 ≤ L) :
    Integrable (N.clipCost W ν p b L) N.publicLaw.toMeasure :=
  (((Nets.singleRoot_integrable N) W hν p b (N.depth_one b)).sub
    ((Nets.singleRoot_integrable N) W hν p b hL)).abs.integral_prod_left

theorem clipping_le (hν : Row β ν) (p : Part) (b : Bool) (hL : 1 ≤ L) :
    (∫ σ, |N.clipping W ν p b L σ| ∂ν.toMeasure) ≤
      N.intensity b * (2 * ∫ ω, N.clipCost W ν p b L ω ∂N.publicLaw.toMeasure) := by
  have hi := (Nets.singleRoot_integrable N) W hν p b hL
  have hj := (Nets.singleRoot_integrable N) W hν p b (N.depth_one b)
  have hd := Trim.center_average (ν := ν) (X := N.singleRoot W ν p b L)
    (Y := N.singleRoot W ν p b (N.depth b)) hi hj
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hd (N.intensity_pos b).le)
  rw [← integral_const_mul]
  refine le_of_eq (integral_congr_ae (.of_forall fun σ => ?_))
  dsimp only
  rw [← abs_of_pos (N.intensity_pos b),← abs_mul,mul_sub]
  rfl

theorem clipSmall (hν : Row β ν) (b : Bool) (hL : 1 ≤ L)
    (hs : ∀ p, (∫ ω, N.clipCost W ν p b L ω ∂N.publicLaw.toMeasure) ≤
      D * M ^ q * Real.exp (-(a * M))) :
    N.ClipSmall W ν b L a (2 * D) q M := by
  intro p
  refine ((Nets.clipping_le N) W hν p b hL).trans ?_
  rw [mul_assoc (2 : ℝ),mul_assoc (2 : ℝ)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (hs p) zero_le_two) (N.intensity_pos b).le

end Nets

end

section

variable {β : ℝ}

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin

open NonGaussian

namespace Nets
open Stress.Fixed.Construction.Mesh.Root.Nets

variable (N : Nets) (W : Grid.Window) {ν : Grid.Law} {L E : ℝ}

theorem fixed_cost (hν : Row β ν) (p : Part) (b : Bool) (hL : 1 ≤ L)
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

theorem public_cost (hν : Row β ν) (p : Part) (b : Bool) (hL : 1 ≤ L)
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
    (Nets.clipCost_integrable N) W hν p b hL
  change (∫ ω, F ω ∂offsetLaw.toMeasure.prod
    ((uniformGroup 3).toMeasure.prod Height.law.toMeasure)) ≤ C
  rw [integral_prod _ hi]
  refine (integral_mono_ae hi.integral_prod_left (integrable_const C) ?_).trans_eq
    (by rw [integral_const,probReal_univ,one_smul])
  filter_upwards [hi.prod_right_ae] with x hx
  rw [integral_prod _ hx]
  refine (integral_mono hx.integral_prod_left (integrable_const C)
    (fun g => (Nets.fixed_cost N) W hν p b hL h x g)).trans_eq ?_
  rw [integral_const,probReal_univ,one_smul]

end Nets

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Mesh.Root
end
