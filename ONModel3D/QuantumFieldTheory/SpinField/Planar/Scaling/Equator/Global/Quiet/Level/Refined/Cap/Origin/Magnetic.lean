module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Origin.Double
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Norm.Source
import Mathlib.Tactic.Linarith

/-! The exterior quarter coefficient belongs to the physical magnetic subspace. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Origin

open Critical Critical.Interaction Filter MeasureTheory Real Set
open Planar.Recovery.Plane (future space)
open QFTInfra.Foundation (Point)
open Selection.Letter.Packet.Field.Plane (zeroMirror zeroMirror_component)
open Collision.Mirror (reflect point point_apply reflect_apply)
open Cap.Scalar (Test generated generators)
open UniqueCFT.Modular (Cyclic standard)
open scoped Topology Matrix ContDiff InnerProductSpace

variable {Q : FieldLaw 2} {c Δ A ε : ℝ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {j : space Q →ₗᵢ[ℂ] H} {d : Scalar.Law Q c Δ} {F : Point 2 → ℝ}
    {X : Lp ℝ 2 Q.toMeasure}
    {hr : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure}

def Behind (F : Point 2 → ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ future, F x ≠ 0 → x 2 ≤ -ε

theorem Behind.outside (h : Behind F) : Quarter.Outside F := by
  obtain ⟨ε,he,h⟩ := h
  intro x hx hy
  by_contra h'
  linarith only [h x hx h',he,hy]

theorem magnetic (j : space Q →ₗᵢ[ℂ] H) (d : Scalar.Law Q c Δ)
    (hr : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure)
    (hΔ : Δ ∈ Ioo (0:ℝ) (3/2)) (h : Upper (3-Δ) A F)
    (ho : Behind F) (hv : DensityReads d.unit (future.indicator F) X) :
    ∃ hy : MemLp (fun w => exp (Quarter.turn d.tilts hr X w)) 2 Q.toMeasure,
      j (expVector hy) ∈ generated (generators j c) := by
  obtain ⟨ε,hε,hb⟩ := ho
  let Y (n : ℕ) := Quarter.turn d.tilts hr (Level.reading d.unit (h.cut n))
  have ht : Tendsto Y atTop (𝓝 (Quarter.turn d.tilts hr X)) :=
    ((Quarter.turn d.tilts hr).continuous.tendsto X).comp (hv.limit hΔ h.exhaust)
  have hh (n : ℕ) : ∃ a : Test Q c, Y n = Level.reading d.unit a.f := by
    refine double d hr (h.exhaust.window n) hε ?_
    intro x hx
    have hf : F x ≠ 0 := by
      intro h'
      exact hx (by rw [Upper.cut_apply,h',zero_mul])
    exact hb x (h.cut_support n (subset_closure hx)) hf
  choose a ha using hh
  obtain ⟨B,hB⟩ := ht.norm.bddAbove_range
  let σ := max 1 B
  have hσ : 0 < σ := zero_lt_one.trans_le (le_max_left _ _)
  have hy (n : ℕ) : Tame Q.toMeasure rate σ (Y n) := by
    have hn := (show ‖Y n‖ ≤ B from hB ⟨n,rfl⟩).trans (le_max_right 1 B)
    rw [ha] at hn ⊢
    exact Level.Even.tame_reading d.unit d.regular hσ (a n).window hn
  have hz := Level.Even.tame_limit hy ht
  have he := Level.Polar.expVector_tendsto hσ hy hz ht j
  refine ⟨_,mem_closure_of_tendsto he (.of_forall fun n => ?_)⟩
  refine Submodule.subset_span ⟨a n,congrArg j ?_⟩
  exact expVector_congr (a n).finite _ (by rw [ha]; exact (reading_ae d.unit _).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Origin
end
