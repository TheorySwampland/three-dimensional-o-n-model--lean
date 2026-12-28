module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Coupling
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Magnetic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Record
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Generate

/-! The same finite record approximates the conditional mean in the
limit and the conditional means given the full lattice cube. Compare
the two records at fixed length on the original coupling. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Strong

open Critical Filter MeasureTheory Scaling NonGaussian
open scoped Topology
local notation "Ω" => SpinConfiguration 2

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {π : ℕ → Ξ → Ω} {G : Ξ → Field 2} {ν : ProbabilityMeasure Ω}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing} {μ : FieldLaw 2}

theorem cylinder (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hs : Recovery.Layer.ThreeStep hν)
    (ha : Vanishing a) (h : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ))
    (hμ : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hp : ∀ n, Measurable (π n)) (hl : ∀ n, ρ.map (π n) = ν.toMeasure)
    (hG : Measurable G) (hg : ρ.map G = μ.toMeasure)
    (ht : ∀ f : SpinTest 2, TendstoInMeasure ρ
      (fun n ξ => Mesh.field S z (a n) (π n ξ) f) atTop (fun ξ => G ξ f))
    (Y : Field 2 → ℝ) (hY : Exterior.Cylinder Exterior.region Y)
    (hy : ∀ ω, Y ω ∈ Set.Icc (0:ℝ) 1) :
    Tendsto (fun n => ∫ ξ, (Mesh.physical ν (a n) (Y ∘ Mesh.field S z (a n)) (π n ξ) -
      (μ.toMeasure[Y | Magnetic.info cube]) (G ξ))^2 ∂ρ) atTop (𝓝 0) := by
  obtain ⟨b,hb⟩ := Recovery.generates μ
  let L (n : ℕ) := Mesh.field S z (a n)
  let T (n : ℕ) := Mesh.physical ν (a n) (Y ∘ L n)
  let P := μ.toMeasure[Y | Magnetic.info cube]
  have hL (n) : Measurable (L n) := (lattice_scaled hS z (a n)).1
  have mt (n) : Measurable (T n) := Mesh.physical_measurable ..
  have hT (n) : MemLp (T n) 2 ν.toMeasure :=
    Mesh.physical_memLp ν (a n) (hY.memLp_comp ν.toMeasure (hL n))
  have mp : Measurable P :=
    stronglyMeasurable_condExp.measurable.mono (Magnetic.info_le cube) le_rfl
  have hP : MemLp P 2 μ.toMeasure := (hY.memLp μ.toMeasure).condExp one_le_two
  have hu : Tendsto (fun j => ∫ ω, (Record.mean μ b j Y (Cell.read b j ω) - P ω)^2
      ∂μ.toMeasure) atTop (𝓝 0) := by
    refine (Record.tendsto μ b hY.continuous.measurable hy).congr fun j => integral_congr_ae ?_
    filter_upwards [Magnetic.conditional hb ((hY.memLp μ.toMeasure).integrable one_le_two)]
      with ω he
    exact congrArg (fun p => (Record.mean μ b j Y (Cell.read b j ω) - p)^2) he.symm
  refine Coupling.transfer (F := fun n => L n ∘ π n) (Z := fun n => T n ∘ π n)
    (P := P) (u := fun j => Record.mean μ b j Y) (fun n => (hL n).comp (hp n)) hG hg hb ht
    (fun n => (mt n).comp (hp n)) ?_ mp hP.integrable_sq hu ?_
  · intro n
    have hT' : MemLp (T n) 2 (ρ.map (π n)) := by
      rw [hl n]
      exact hT n
    exact (hT'.comp_of_map (hp n).aemeasurable).integrable_sq
  intro ε he
  have hest := Mesh.estimate hν hS hs hb ha h hμ hY.continuous hy
    (Eventually.of_forall fun n => Exterior.depends hS z (a n) hY) he
  filter_upwards [hest] with j hj
  filter_upwards [hj] with n hn
  let U (σ : Ω) := (T n σ - Record.mean μ b j Y (Cell.read b j (L n σ)))^2
  have hm : Measurable U :=
    ((mt n).sub (Coupling.row_measurable b j (Record.mean μ b j Y) (hL n))).pow_const 2
  have eq := integral_map (μ := ρ) (hp n).aemeasurable hm.aestronglyMeasurable
  rw [hl n] at eq
  exact eq.symm.trans_lt hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Strong
