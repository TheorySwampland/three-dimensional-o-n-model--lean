module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Band.Tree.Full

/-! A band experiment that reports the outer initial letters
themselves. The inner endpoint uses the true reverse kernel.
The outer endpoint reads only unobserved history blocks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Separation

open MeasureTheory ProbabilityTheory
open Recovery.Layer.Band Recovery.Layer.Band.Tree
open Recovery.Letter (Sensor Word Joint Model)
open Stress.Fixed.Construction.Mesh.Root
open scoped ProbabilityTheory
local notation "Ω" => SpinConfiguration 2

abbrev Outside (H : Type) (n N : ℕ) := ↥(outer n N) → H

variable {A H U : Type} [Fintype A] [Fintype H]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace H] [MeasurableSingletonClass H]
    [MeasurableSpace U] {c : Site} {L m n : ℕ}
    (P : Tree A H c L) (x : Word H m → U) (N : ℕ)

def right (y : Word A n) : Kernel Ω (Word A n × Outside H n N) :=
  readout P.history (outer n N) (Prod.mk y)

instance right_markov (y : Word A n) : IsMarkovKernel (right P N y) :=
  readout_markov _ _ _

def branches (n : ℕ) : Kernel (Ω × Word A n) (U × Word A n × Outside H n N) :=
  ⟨fun p => (P.left x p.2 ×ₖ right P N p.2) p.1,
    measurable_from_prod_countable_left fun y =>
      (P.left x y ×ₖ right P N y).measurable⟩

instance branches_markov (n : ℕ) : IsMarkovKernel (branches P x N n) :=
  ⟨fun p => inferInstanceAs (IsProbabilityMeasure
    ((P.left x p.2 ×ₖ right P N p.2) p.1))⟩

def sample (n : ℕ) (ν : ProbabilityMeasure Ω) :=
  (coins P.output (box n) ⊗ₖ branches P x N n) ∘ₘ ν.toMeasure

instance sample_probability (ν : ProbabilityMeasure Ω) :
    IsProbabilityMeasure (sample P x N n ν) := by
  unfold sample
  infer_instance

theorem joint (n : ℕ) (ν : ProbabilityMeasure Ω) :
    Joint P.output ν (sample P x N n ν) (fun p => p.2.1) (fun p => p.2.2)
      Prod.fst (P.left x) (right P N) := by
  refine ⟨P.left_markov x,right_markov P N,?_⟩
  intro y D hD
  rw [show (fun p : Word A n × U × Word A n × Outside H n N =>
    (p.1,p.2.1,p.2.2)) = id from rfl,Measure.map_id,sample,
    Recovery.Letter.composed_real _ _ ((measurableSet_singleton _).prod hD)]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  dsimp only
  rw [measureReal_def,Kernel.compProd_apply_prod (measurableSet_singleton _) hD,
    lintegral_singleton,ENNReal.toReal_mul,mul_comm,← measureReal_def,coins_mass]
  rfl

def model (ν : ProbabilityMeasure Ω) {δ : ℝ} (h : P.output.Small n (domain n) δ) :
    Model ν (sample P x N n ν) (fun p => p.2.1) (fun p => p.2.2) Prod.fst m δ where
  origin := c
  radius := L
  sensor := P.output
  left := P.left x
  right := right P N
  joint := joint P x N n ν
  near y := readout_support (P.reverse y) (box m) x
  far y := by
    intro σ τ he
    apply readout_support P.history (outer n N) (Prod.mk y)
    intro i hi
    exact he i fun h' => (Finset.mem_sdiff.mp (Block.mem_region.mp hi)).2
      (Critical.Cut.box_subset (Nat.sub_le n 4) (Block.mem_region.mp h'))
  small := h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Separation
