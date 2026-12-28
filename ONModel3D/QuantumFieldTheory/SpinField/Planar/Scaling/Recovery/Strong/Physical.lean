module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Cluster
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Dual
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Standard
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Coloured

/-! A uniform conditional estimate against all exterior readings in the
reflected cube. The cut sequence is fixed by the limiting law and the
conditional expectation uses the complete physical spins. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Strong.Mesh

open Critical Filter MeasureTheory Scaling NonGaussian
open Cell (Row atom mean read information)
open Stress.Fixed Stress.Fixed.Construction.Displacement
open QFTInfra.Lattice.MaximalCorrelation (axisReflection)
open scoped Topology

local notation "Ω" => SpinConfiguration 2
variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily}
    {z : Spacing → Spacing} {a : ℕ → Spacing} {μ : FieldLaw 2}
    {b : ℕ → Cut} {d : ℝ}

def sites (t : Spacing) := location t ⁻¹' cube

def physical (ν : ProbabilityMeasure Ω) (t : Spacing) (Y : Ω → ℝ) :=
  ν.toMeasure[Y | information (sites t)]

theorem physical_measurable (ν : ProbabilityMeasure Ω) (t : Spacing) (Y : Ω → ℝ) :
    Measurable (physical ν t Y) :=
  stronglyMeasurable_condExp.measurable.mono (Cell.information_le (sites t)) le_rfl

theorem uniform (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hs : Recovery.Layer.ThreeStep hν) (hb : Generates μ b)
    (ha : Vanishing a) (h : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ))
    (hμ : μ.toMeasure ≠ Measure.dirac (0 : Field 2)) (hd : 0 < d) :
    ∀ᶠ j : ℕ in atTop, ∀ᶠ i : ℕ in atTop,
      ∀ Y : Ω → ℝ, Measurable Y → (∀ σ, Y σ ∈ Set.Icc (0:ℝ) 1) →
        DependsOn Y (axisReflection 0 0 '' sites (a i)) →
          let F := field S z (a i)
          (∫ σ, (physical ν (a i) Y σ - mean ν b j F Y (read b j (F σ))) ^ 2
            ∂ν.toMeasure) < d := by
  obtain ⟨η,hη,c,hc,_,_,hg⟩ := Thermal.Length.Remote.growth Current.bounded_twist
  have hr : ∀ n, Charge.Regular (boxSum ν) (3/2+η) c⁻¹ n := by
    rw [StatisticalMechanics.free_unique hν Threshold.free_at_chi]
    exact hg.regular hc
  have he := Cluster.pairing hν hS hη (inv_pos.mpr hc) hr hs hb ha h hμ hd
  filter_upwards [he] with j hj
  filter_upwards [hj] with i hi Y hY hy hy' F
  have hf : Measurable F := (lattice_scaled hS z (a i)).1
  have hu : DependsOn (fun σ => read b j (F σ)) (sites (a i)) :=
    Cell.depends_read b j fun k => Cell.lattice_test hS z (a i) (hb.1 k.val).1
  exact Dual.bound ν b j hf hu hY hy (hi Y
    ⟨hY, fun σ => (abs_of_nonneg (hy σ).1).trans_le (hy σ).2⟩ hy')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Strong.Mesh
end
