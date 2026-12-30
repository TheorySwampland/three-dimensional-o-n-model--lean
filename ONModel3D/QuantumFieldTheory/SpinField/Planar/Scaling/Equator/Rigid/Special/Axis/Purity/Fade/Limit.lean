module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Fade.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Pinch.Small
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Reading

/-! A uniformly bounded reading with nonnegative matrix entries on a
sufficiently small disk acts, between two unit heats, within any prescribed
tolerance of its vacuum scalar. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Fade

open Filter MeasureTheory StatisticalMechanics NonGaussian
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Plane
open Equator.Plane (Bit data sample block)
open Equator.Plane.Bridge (Config Row area hit)
open Equator.Loop.Time.Light.Ultra
open Thermal.Dose.Transport.Physical.Pinch (Fades)
open scoped Topology InnerProductSpace Matrix.Norms.L2Operator ComplexOrder

attribute [-instance] WithCStarModule.instCStarModuleComplex

variable {ν : ProbabilityMeasure Config} (hν : IsFreeBoundaryState betaChi ν)
    {U : Ultrafilter ℕ} {W : Ultrafilter (ℕ × ℕ)}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop) {t : ℕ → ℝ} (ht : Tendsto t U atTop)

local notation "H" => Hilbert hν (nested_le U hW) ht
local notation "J" => toWhole hν hW ht
local notation "O" => observe hν (nested_le U hW) ht
local notation "κ" => time hν (nested_le U hW) ht Complex.I
local notation "Ω" => origin hν (nested_le U hW) ht

private theorem reading_limit (X : operators Wave.Layer) (x : H) (ξ : sections (family ν))
    (hx : vector U ξ = J x) :
    Tendsto (fun i => ⟪ξ.val i,Edge.rowWeak ν W i X (ξ.val i)⟫_ℂ) U (𝓝 ⟪x,O X x⟫_ℂ) := by
  have hl := matrix_element U (Edge.genuine ν W X) ξ ξ
  rw [hx,← genuine_pullback hν hW X,Recover.pullback_inner,embed_toWhole,← observe_inner] at hl
  exact hl

private theorem centered_limit (X : operators Wave.Layer) (x : H) (ξ : sections (family ν))
    (hx : vector U ξ = J x) :
    Tendsto (fun i => error (Edge.rowWeak ν W i X) ((step hν ^ count t 1 i) (ξ.val i))) U
      (𝓝 (⟪κ x,O X (κ x)⟫_ℂ - ⟪Ω,O X Ω⟫_ℂ * ⟪κ x,κ x⟫_ℂ)) := by
  let η := act (wholePower (step hν) (step_norm hν) (count t 1)) ξ
  have he : vector U η = J (κ x) := by
    have h := toWhole_heat hν hW ht zero_lt_one x
    rw [Complex.ofReal_one,one_mul,← hx,operator_vector] at h
    exact h.symm
  have hn := inner_vector U η η
  rw [he,(J).inner_map_map] at hn
  exact (reading_limit hν hW ht X _ η he).sub
    ((reading_limit hν hW ht X Ω (Plane.vacuum ν) (toWhole_origin hν hW ht).symm).mul hn)

/-- Uniform suppression of the centered diagonal of every nonnegative contraction. -/
theorem fades : Fades hν hW ht κ := by
  intro ε hε
  obtain ⟨r,hr,hs⟩ := radius hν hW ht hε
  refine ⟨r,hr,fun P X hP hX hK x hx => ?_⟩
  obtain ⟨ξ,hξ⟩ := vector_surjective U (n := fun i => ⌊t i⌋₊) (E := family ν)
    (tendsto_nat_floor_atTop.comp ht) (J x)
  have hn := norm_vector U ξ
  rw [hξ,(J).norm_map] at hn
  have hl := (centered_limit hν hW ht X x ξ hξ).norm
  have hsq : ‖x‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg x) hx
  exact (le_of_tendsto_of_tendsto hl ((hn.pow 2).const_mul ε)
    ((hs P X hP hX hK).mono fun i hi => hi (ξ.val i))).trans (mul_le_of_le_one_right hε.le hsq)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Purity.Fade
end
