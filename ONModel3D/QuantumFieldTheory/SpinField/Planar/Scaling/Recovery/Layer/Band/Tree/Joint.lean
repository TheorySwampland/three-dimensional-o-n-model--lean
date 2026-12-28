module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Band.Tree.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Model

/-! The terminal array, a near reading of the histories, and a
possibly overlapping terminal window. The part of that window already
in the report may be reused at the far end. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Band.Tree

open MeasureTheory ProbabilityTheory
open Letter (Sensor Word Joint Model)
open Stress.Fixed.Construction.Mesh.Root
open scoped ProbabilityTheory
local notation "Ω" => SpinConfiguration 2

variable {A H U V : Type} [Fintype A] [Fintype H]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace H] [MeasurableSingletonClass H]
    [MeasurableSpace U] [MeasurableSpace V]
    {c : Site} {L m n : ℕ} (P : Tree A H c L)
    (T : Finset Site) (x : Word H m → U) (z : Word A n → (↥T → A) → V)

def left (y : Word A n) : Kernel Ω U := readout (P.reverse y) (box m) x

def right (y : Word A n) : Kernel Ω V := readout P.output T (z y)

instance left_markov (y : Word A n) : IsMarkovKernel (P.left x y) :=
  readout_markov _ _ _

instance right_markov (y : Word A n) : IsMarkovKernel (P.right T z y) :=
  readout_markov _ _ _

def branches : Kernel (Ω × Word A n) (U × V) :=
  ⟨fun p => (P.left x p.2 ×ₖ P.right T z p.2) p.1,
    measurable_from_prod_countable_left fun y =>
      (P.left x y ×ₖ P.right T z y).measurable⟩

instance branches_markov : IsMarkovKernel (P.branches T x z) :=
  ⟨fun p => inferInstanceAs (IsProbabilityMeasure
    ((P.left x p.2 ×ₖ P.right T z p.2) p.1))⟩

def sample (ν : ProbabilityMeasure Ω) : Measure (Word A n × U × V) :=
  (coins P.output (box n) ⊗ₖ P.branches T x z) ∘ₘ ν.toMeasure

instance sample_probability (ν : ProbabilityMeasure Ω) :
    IsProbabilityMeasure (P.sample T x z ν) := by
  unfold sample
  infer_instance

theorem event (ν : ProbabilityMeasure Ω) (y : Word A n)
    {D : Set (U × V)} (hD : MeasurableSet D) :
    (P.sample T x z ν).real ({y} ×ˢ D) =
      ∫ σ, P.output.weight y σ * ((P.left x y ×ₖ P.right T z y) σ).real D ∂ν.toMeasure := by
  rw [sample,Letter.composed_real _ _ ((measurableSet_singleton _).prod hD)]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  dsimp only
  rw [measureReal_def,Kernel.compProd_apply_prod (measurableSet_singleton _) hD,
    lintegral_singleton,ENNReal.toReal_mul,mul_comm,← measureReal_def,coins_mass]
  rfl

theorem joint (ν : ProbabilityMeasure Ω) :
    Joint P.output ν (P.sample T x z ν) (fun p => p.2.1) (fun p => p.2.2)
      Prod.fst (P.left x) (P.right T z) := by
  refine ⟨P.left_markov x,P.right_markov T z,?_⟩
  intro y D hD
  rw [show (fun p : Word A n × U × V => (p.1,p.2.1,p.2.2)) = id from rfl,
    Measure.map_id]
  exact P.event T x z ν y hD

def model (ν : ProbabilityMeasure Ω) (hT : Disjoint T (domain n))
    {δ : ℝ} (h : P.output.Small n (domain n) δ) :
    Model ν (P.sample T x z ν) (fun p => p.2.1) (fun p => p.2.2) Prod.fst m δ where
  origin := c
  radius := L
  sensor := P.output
  left := P.left x
  right := P.right T z
  joint := P.joint T x z ν
  near y := readout_support (P.reverse y) (box m) x
  far y := by
    intro σ τ he
    apply readout_support P.output T (z y)
    intro i hi
    exact he i fun h' => Finset.disjoint_left.mp hT (Block.mem_region.mp hi)
      (Block.mem_region.mp h')
  small := h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Band.Tree
end
