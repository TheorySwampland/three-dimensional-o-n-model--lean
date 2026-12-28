module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Block.World
public import UniqueCFT.Lattice.Report.Law
public import UniqueCFT.Observation.CellLaw
public import Mathlib.Probability.Independence.Integration

/-! Independent finite letters sampled from the spins in their own
tiles. Both the finite word and its site-wise realization have
strictly positive probabilities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter

open MeasureTheory ProbabilityTheory UniqueCFT.Observation
open UniqueCFT.Report (Law)
open Stress.Fixed.Construction.Mesh.Root
open Block (tile)
local notation "Ω" => SpinConfiguration 2

abbrev Word (A : Type) (n : ℕ) := ↥(box n) → A

/-- The location of the origin and odd width are common to the
sampling law and the subsequent local spin updates. -/
structure Sensor (A : Type) [Fintype A] (c : Site) (L : ℕ) where
  read : Ω → Site → Law A
  measurable : ∀ i a, Measurable fun σ => (read σ i).mass a
  support : ∀ i a, DependsOn (fun σ => (read σ i).mass a) (tile c L i : Set Site)

namespace Sensor

variable {A : Type} [Fintype A] {c : Site} {L n : ℕ} (P : Sensor A c L)

def array (n : ℕ) (σ : Ω) := Law.array (fun i : ↥(box n) => P.read σ i.val)

def weight (y : Word A n) (σ : Ω) := (P.array n σ).mass y

theorem weight_pos (y : Word A n) (σ : Ω) : 0 < P.weight y σ :=
  (P.array n σ).positive y

theorem weight_test (y : Word A n) : Stress.Fixed.Gap.Report.Test (P.weight y) 1 :=
  ⟨Finset.measurable_prod _ (fun i _ => P.measurable i.val (y i)),fun σ =>
    (abs_of_pos (P.weight_pos y σ)).trans_le ((P.array n σ).le_one y)⟩

variable [MeasurableSpace A]

def coin (σ : Ω) (v : Site) : Measure A := finiteLaw (P.read σ v).mass

instance coin_probability (σ : Ω) (v : Site) : IsProbabilityMeasure (P.coin σ v) :=
  finiteLaw_probability (fun i => ((P.read σ v).positive i).le) (P.read σ v).total

def draw (n : ℕ) (σ : Ω) : Measure (Word A n) :=
  Measure.pi fun i : ↥(box n) => P.coin σ i.val

instance draw_probability (n : ℕ) (σ : Ω) : IsProbabilityMeasure (P.draw n σ) := by
  unfold draw
  infer_instance

theorem independent (n : ℕ) (σ : Ω) :
    iIndepFun (fun i : ↥(box n) => fun y : Word A n => y i) (P.draw n σ) :=
  iIndepFun_pi (μ := fun i : ↥(box n) => P.coin σ i.val)
    (X := fun _ => id) fun _ => measurable_id.aemeasurable

variable [MeasurableSingletonClass A]

theorem draw_mass (σ : Ω) (y : Word A n) :
    (P.draw n σ).real {y} = P.weight y σ := by
  have he : P.draw n σ {y} = ENNReal.ofReal (P.weight y σ) := by
    rw [draw,Measure.pi_singleton]
    have hf (i : ↥(box n)) :
        P.coin σ i.val {y i} = ENNReal.ofReal ((P.read σ i.val).mass (y i)) := by
      classical
      simp [coin,finiteLaw,Set.indicator]
    simp_rw [hf]
    exact (ENNReal.ofReal_prod_of_nonneg
      (fun (i : ↥(box n)) _ => ((P.read σ i.val).positive (y i)).le)).symm
  exact (congrArg ENNReal.toReal he).trans (ENNReal.toReal_ofReal (P.weight_pos y σ).le)

theorem integral_draw (σ : Ω) (F : Word A n → ℝ) :
    (∫ y, F y ∂P.draw n σ) = ∑ y, P.weight y σ * F y := by
  rw [integral_fintype (Integrable.of_finite (f := F) (μ := P.draw n σ))]
  simp_rw [draw_mass,smul_eq_mul]

end Sensor

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter
end
