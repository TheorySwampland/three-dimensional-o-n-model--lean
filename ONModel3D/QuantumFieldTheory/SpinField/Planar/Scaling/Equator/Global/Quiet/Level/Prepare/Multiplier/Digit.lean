module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Multiplier.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Word.Choose
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Far.Pullback

/-! Approximation by bounded lattice readings in one rectangle gives a
contractive multiplier on the physical net. The operator acts on every
ambient reading after projecting it to the plane. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Critical Filter MeasureTheory NonGaussian
open Equator.Loop.Time
open Recovery.Plane (Realization project space)
open Recovery.Plane.Embedding (j)
open Recovery.Plane.Hole (Reading)
open Light.Plane (rectangle observe localNet)
open Rigid.Special.Axis.Probe (Fits choose_digits digit_action digit_self)
open Selection.Letter.Packet.Field.Plane (zeroRecord zeroRecord_le)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter Light.Index}
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {Q : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {p : RealTest} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure Q π G (fun n => Recovery.Strong.Mesh.field S (probeUnit ν S p) (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S (probeUnit ν S p) (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hu : (U : Filter ℕ) ≤ atTop) (hv : (V : Filter Light.Index) ≤ Light.mesh U)
    (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)

local notation "j₀" => j r hν hS ha hl hn hu hv ht he
local notation "htU" => ht.mono_left hu

/-- Keep the operator norm bound when selecting the converging digit
on each mesh. -/
theorem multiplier_of_fits {X : Field 2 → ℝ} (hX : Measurable[zeroRecord] X)
    (hb : ∀ φ, |X φ| ≤ 1) {d e : ℂ}
    (h : ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∃ b, Fits t (rectangle d e) n b ∧
      (∫ ξ, (b.value (π n ξ) - X (G ξ))^2 ∂ρ) ≤ ε) :
    Multiplier (localNet hν hv htU (rectangle d e)) j₀ 1 X := by
  obtain ⟨b,hfit,hc⟩ := choose_digits
    (fun n b => ∫ ξ, (b.value (π n ξ) - X (G ξ))^2 ∂ρ)
    (fun _ _ => integral_nonneg fun _ => sq_nonneg _) h
  let P (i : ℕ) := (b i).s.image Prod.fst
  have hi : Light.Plane.InRect V t (rectangle d e) (fun i _ => P i) := by
    refine ⟨d,e,Set.Subset.refl _,.of_forall fun p x hx => ?_⟩
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hx
    exact hfit p.1 k hk
  have ho := Reading.multiplier_on b P hv
    (fun _ _ hj => Finset.mem_image_of_mem Prod.fst hj)
  refine ⟨observe hν hv htU (Reading.multiplier b),Light.Plane.observe_mem hν hv htU hi ho,
    digit_self hν hu hv ht b,?_,fun Y => ?_⟩
  · rw [← Light.Plane.realize_observe]
    exact (Lower.Far.pull_norm _ _).trans (Reading.norm_operator_multiplier b V)
  let A : Rigid.Special.Axis.Margin.Sequence.Reading Q zeroRecord :=
    ⟨X,hX.aestronglyMeasurable,1,.of_forall hb⟩
  refine ⟨A.ambientMul Y,A.ambientMul_apply Y,?_⟩
  rw [digit_action r hν hS ha hl hn hu hv ht he hX hb hc,A.project_ambientMul]
  refine congrArg j₀ (Subtype.ext (Lp.ext ?_))
  rw [Recovery.Plane.Sheet.multiplier_apply]
  exact (Recovery.Plane.Sheet.mul_ae _ _ _ _ _).trans (A.multiplier_apply _).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
