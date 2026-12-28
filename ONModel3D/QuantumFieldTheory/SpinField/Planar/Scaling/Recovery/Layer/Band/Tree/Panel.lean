module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Band.Tree.Definition
public import Mathlib.Probability.Kernel.Composition.MapComap
public import Mathlib.Probability.ProductMeasure

/-! Reading a finite set of blocks as a kernel. Projection to a
smaller set discards the unused private draws. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Band.Tree

open MeasureTheory ProbabilityTheory
open UniqueCFT.Observation (finiteLaw finiteLaw_probability)
open UniqueCFT.Report (Law)
open Stress.Fixed.Construction.Mesh.Root
open Letter (Sensor Word)
local notation "Ω" => SpinConfiguration 2

variable {B U : Type} [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [MeasurableSpace U] {c : Site} {L n : ℕ} (Q : Sensor B c L)

def panel (S : Finset Site) (σ : Ω) : Law (↥S → B) :=
  Law.array fun i : ↥S => Q.read σ i.val

def coins (S : Finset Site) : Kernel Ω (↥S → B) where
  toFun σ := finiteLaw (panel Q S σ).mass
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro s _
    simp only [finiteLaw,Measure.sum_apply_of_countable,smul_apply,smul_eq_mul,tsum_fintype]
    refine Finset.measurable_sum _ fun h _ => Measurable.mul ?_ measurable_const
    exact (Finset.measurable_prod _ fun i _ => Q.measurable i.val (h i)).ennreal_ofReal

instance coins_markov (S : Finset Site) : IsMarkovKernel (coins Q S) :=
  ⟨fun σ => finiteLaw_probability (fun h => ((panel Q S σ).positive h).le) (panel Q S σ).total⟩

theorem coins_mass (S : Finset Site) (σ : Ω) (h : ↥S → B) :
    (coins Q S σ).real {h} = (panel Q S σ).mass h := by
  classical
  change (finiteLaw (panel Q S σ).mass).real {h} = _
  simp [measureReal_def,finiteLaw,Set.indicator,((panel Q S σ).positive h).le]

theorem coins_eq (S : Finset Site) (σ : Ω) :
    coins Q S σ = (Measure.infinitePi (Q.coin σ)).map S.restrict := by
  rw [Measure.infinitePi_map_restrict]
  apply Measure.ext_of_singleton
  intro h
  rw [← ofReal_measureReal,coins_mass,Measure.pi_singleton]
  have he (i : ↥S) :
      Q.coin σ i.val {h i} = ENNReal.ofReal ((Q.read σ i.val).mass (h i)) := by
    classical
    simp [Sensor.coin,finiteLaw,Set.indicator]
  simp_rw [he]
  exact ENNReal.ofReal_prod_of_nonneg (fun (i : ↥S) _ => ((Q.read σ i.val).positive (h i)).le)

def extract {m n : ℕ} (h : m ≤ n) (w : Word B n) : Word B m :=
  fun i => w ⟨i.val,Critical.Cut.box_subset h i.property⟩

theorem projection {m n : ℕ} (h : m ≤ n) (σ : Ω) :
    (coins Q (box n) σ).map (extract h) = coins Q (box m) σ := by
  rw [coins_eq,coins_eq,Measure.map_map (measurable_of_finite (extract (B := B) h))
    (Finset.measurable_restrict (box n))]
  rfl

def readout (S : Finset Site) (f : (↥S → B) → U) : Kernel Ω U :=
  (coins Q S).map f

instance readout_markov (S : Finset Site) (f : (↥S → B) → U) :
    IsMarkovKernel (readout Q S f) :=
  Kernel.IsMarkovKernel.map _ (measurable_of_finite _)

theorem readout_support (S : Finset Site) (f : (↥S → B) → U) :
    DependsOn (readout Q S f) (Block.region c L S : Set Site) := by
  intro σ τ he
  have hh : panel Q S σ = panel Q S τ := by
    have hp (i : ↥S) : Q.read σ i.val = Q.read τ i.val := by
      ext b
      exact Q.support i.val b fun x hx => he x (Block.tile_subset i.property hx)
    exact congrArg Law.array (funext hp)
  rw [readout,Kernel.map_apply _ (measurable_of_finite _),
    Kernel.map_apply _ (measurable_of_finite _)]
  change (finiteLaw (panel Q S σ).mass).map _ = (finiteLaw (panel Q S τ).mass).map _
  rw [hh]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Band.Tree
end
