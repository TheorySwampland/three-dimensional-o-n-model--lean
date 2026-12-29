module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Word.Digit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Plane.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Sheet.Transfer
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Plane.Local

/-! A bounded digit sequence converging on the original coupling acts
by the limiting multiplier on every vector of the magnetic Hilbert space. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe

open Critical Filter MeasureTheory StatisticalMechanics
open Equator.Loop.Time
open Recovery.Plane Recovery.Plane.Embedding
open Recovery.Plane.Hole (Reading)
open Light.Ultra (sections vector operator operator_vector)
open Light.Plane (embed embed_vector selected selected_limit family observe realize)
open Selection.Letter.Packet.Field.Plane (zeroRecord)
open NonGaussian (betaChi)
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {U : Ultrafilter ℕ} {V : Ultrafilter Light.Index}

theorem embed_cut (hν : IsFreeBoundaryState betaChi ν)
    (hv : (V : Filter Light.Index) ≤ Light.mesh U) (b : ℕ → Reading)
    (x : sections (family ν)) :
    operator V (Reading.multiplier b) (embed hν hv (vector U x)) =
      embed hν hv (operator U (Sheet.Transfer.whole (fun n => cut hν (b n))
        (fun n => cut_norm hν (b n))) (vector U x)) := by
  rw [embed_vector,operator_vector,operator_vector,embed_vector]
  apply Light.Ultra.vector_eq
  apply Eventually.filter_mono hv
  apply Light.eventually_mesh.mpr
  refine .of_forall fun i => ?_
  have hs := (selected_limit hν (pure i)).eventually (eventually_ge_atTop (b i).s)
  rw [Light.eventually_mesh,eventually_pure] at hs
  filter_upwards [hs] with n hn
  filter_upwards [hn] with k hk
  exact restrict_cut hν b (i,n,k) hk (x.val i)

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {μ : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure μ π G (fun n => Recovery.Strong.Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hu : (U : Filter ℕ) ≤ atTop) (hv : (V : Filter Light.Index) ≤ Light.mesh U)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)
    {H : Field 2 → ℝ} (hH : Measurable[zeroRecord] H) (hb : ∀ φ, |H φ| ≤ 1)
    {b : ℕ → Reading}
    (hs : Tendsto (fun n => ∫ ξ, ((b n).value (π n ξ) - H (G ξ))^2 ∂ρ) atTop (𝓝 0))

local notation "j₀" => j r hν hS ha hl hn hu hv ht he
local notation "htU" => ht.mono_left hu

include hs in
theorem digit_action (x : space μ) :
    observe hν hv htU (Reading.multiplier b) (j₀ x) =
      j₀ (Sheet.multiplier μ H hH hb x) := by
  apply ext_inner_left ℂ
  intro y
  rw [← Light.Plane.realize_observe,Light.Recover.pullback_inner,j_realize]
  let X := Sheet.multiplier μ H hH hb x
  have hw : operator V (Reading.multiplier b) (Embedding.physical r hν hS ha hl hn hu hv x) =
      Embedding.physical r hν hS ha hl hn hu hv X := by
    change operator V _ (embed hν hv (vector U (lattice r x))) =
      embed hν hv (vector U (lattice r X))
    rw [embed_cut,operator_vector]
    apply congrArg (embed hν hv)
    apply equal_vector r hu _ (lattice_limit r hν hS ha hl hn X)
    exact Sheet.slab_limit r hν hS ha hl hn (w := fun _ => 0) (by simp)
      (fun n => measurable_value (b n)) (fun n => value_bound (b n)) hH hb hs x
  rw [hw,← j_realize r hν hS ha hl hn hu hv ht he X]
  exact (realize hν hv htU).inner_map_map y (j₀ X)

theorem digit_self (b : ℕ → Reading) :
    IsSelfAdjoint (observe hν hv htU (Reading.multiplier b)) := by
  change star _ = _
  rw [Light.Plane.star_observe,Transfer.multiplier_dagger]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe
