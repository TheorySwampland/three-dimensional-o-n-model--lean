module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Price.Experiment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.White.Price.Current

/-!
# Growth control for the two variations of the posterior integral
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.White.Price

open Filter MeasureTheory ProbabilityTheory
open Gaussian (Table law likelihood)
open scoped Topology

variable {I : Type} [Fintype I] {K : Set ℝ} {F G : ℝ → Table I → ℝ} {a b t : ℝ}

variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]

namespace Experiment

variable (P : Experiment Ω I) {U : Ω → ℝ}

def square (d : ℝ) (U : Ω → ℝ) (t : ℝ) (z : Table I) :=
  P.mass t z ^ d * P.read U t z ^ 2

def first (d : ℝ) (U : Ω → ℝ) (i : I) (t : ℝ) (z : Table I) :=
  current d (P.mass t z) (P.read U t z) (P.read (P.column i) t z)
    (P.read (P.attach U i) t z)

def second (d : ℝ) (U : Ω → ℝ) (i : I) (t : ℝ) (z : Table I) :=
  current d (P.mass t z) (P.read U t z) (P.read (P.attach (P.column i) i) t z)
    (P.read (P.attach (P.attach U i) i) t z)

def contribution (d : ℝ) (U : Ω → ℝ) (i : I) (t : ℝ) (z : Table I) :=
  P.mass t z ^ d * form d (P.mass t z) (P.read U t z) (P.read (P.column i) t z)
    (P.read (P.attach U i) t z)

def term (d : ℝ) (U : Ω → ℝ) (i : I) (t : ℝ) (z : Table I) :=
  velocity P.selector t i *
    (z i * P.first d U i t z - amplitude P.selector t i * P.second d U i t z)

def variation (d : ℝ) (U : Ω → ℝ) (t : ℝ) (z : Table I) :=
  ∑ i, P.term d U i t z

theorem square_tame (hK : IsCompact K) (d : ℝ) (hU : Continuous U) :
    Tame K (P.square d U) :=
  (P.power_tame hK d).mul ((P.read_tame hK hU).pow 2)

theorem current_tame (hK : IsCompact K) (d : ℝ) (hU : Continuous U)
    {V W : Ω → ℝ} (hV : Continuous V) (hW : Continuous W) :
    Tame K (fun t z => current d (P.mass t z) (P.read U t z) (P.read V t z)
      (P.read W t z)) := by
  have hu := P.read_tame hK hU
  have hv := P.read_tame hK hV
  have hw := P.read_tame hK hW
  exact ((((Tame.const K d).mul (P.power_tame hK (d-1))).mul hv).mul (hu.pow 2)).add
    ((((Tame.const K 2).mul (P.power_tame hK d)).mul hu).mul hw)

theorem first_tame (hK : IsCompact K) (d : ℝ) (hU : Continuous U) (i : I) :
    Tame K (P.first d U i) :=
  P.current_tame hK d hU (P.continuous_column i) (P.continuous_attach hU i)

theorem second_tame (hK : IsCompact K) (d : ℝ) (hU : Continuous U) (i : I) :
    Tame K (P.second d U i) :=
  P.current_tame hK d hU (P.continuous_attach (P.continuous_column i) i)
    (P.continuous_attach (P.continuous_attach hU i) i)

theorem contribution_tame (hK : IsCompact K) (d : ℝ) (hU : Continuous U) (i : I) :
    Tame K (P.contribution d U i) := by
  have hu := P.read_tame hK hU
  have hv := P.read_tame hK (P.continuous_column i)
  have hw := P.read_tame hK (P.continuous_attach hU i)
  have he : Tame K (fun t z => P.read U t z * P.read (P.column i) t z / P.mass t z) := by
    simpa only [Real.rpow_neg_one, div_eq_mul_inv] using
      (hu.mul hv).mul (P.power_tame hK (-1))
  exact (P.power_tame hK d).mul (((hw.pow 2).add
    (((Tame.const K (2*d)).mul he).mul hw)).add
      ((Tame.const K (d*(d-1)/2)).mul (he.pow 2)))

theorem amplitude_tame (hK : IsCompact K) (i : I) :
    Tame K (fun t (_ : Table I) => amplitude P.selector t i) :=
  Tame.scalar hK (continuous_amplitude _ _).continuousOn

theorem term_tame (hK : IsCompact K) (d : ℝ) (hU : Continuous U) (i : I) :
    Tame K (P.term d U i) :=
  (Tame.scalar hK (continuous_velocity P.selector i).continuousOn).mul
    (((Tame.coord K i).mul (P.first_tame hK d hU i)).sub
      ((P.amplitude_tame hK i).mul (P.second_tame hK d hU i)))

theorem variation_tame (hK : IsCompact K) (d : ℝ) (hU : Continuous U) :
    Tame K (P.variation d U) :=
  Tame.sum _ (P.term d U) fun i _ => P.term_tame hK d hU i

end Experiment

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.White.Price
end
