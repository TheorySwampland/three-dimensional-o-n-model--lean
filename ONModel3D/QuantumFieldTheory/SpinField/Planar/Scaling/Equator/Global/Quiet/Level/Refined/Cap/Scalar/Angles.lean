module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Scalar.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Scalar.Closed
import Mathlib.Tactic.FunProp

/-! Compact support in the open future leaves a strictly positive
angular interval. The closed scalar subspace is consequently
invariant for real modular time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Scalar

open Critical Filter Real Set MeasureTheory
open UniqueCFT.Modular (standard Cyclic)
open Planar.Recovery.Plane (space)
open QFTInfra.Foundation (Point)
open scoped Topology Matrix

variable {Q : FieldLaw 2} {c : ℝ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem Test.good (a : Test Q c) : ∀ᶠ θ in 𝓝 (0:ℝ), a.Good θ := by
  refine IsCompact.eventually_forall_of_forall_eventually
    (P := fun θ x => 0 < (tiltMatrix θ *ᵥ x) 0) a.support ?_
  intro x hx
  simp only [tiltMatrix_zero]
  have h : Continuous (fun z : ℝ × Point 2 => cos z.1 * z.2 0 + sin z.1 * z.2 2) := by fun_prop
  exact h.continuousAt.eventually_const_lt (by simpa using a.upper x hx)

theorem interval {P : ℝ → Prop} (hp : ∀ᶠ s in 𝓝 (0:ℝ), P s) :
    ∃ b : ℝ, 0 < b ∧ ∀ s ∈ Ioc (0:ℝ) b, P s ∧ s ∈ Ioo (0:ℝ) π := by
  obtain ⟨r,hr,h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((hp.and (eventually_lt_nhds pi_pos)).filter_mono (nhdsWithin_le_nhds (s := Ioi (0:ℝ))))
  refine ⟨r/2,half_pos hr,fun s hs => ?_⟩
  have hu := h (show s ∈ Ioo 0 r from ⟨hs.1,hs.2.trans_lt (half_lt_self hr)⟩)
  exact ⟨hu.1,hs.1,hu.2⟩

def generators (j : space Q →ₗᵢ[ℂ] H) (c : ℝ) : Set H :=
  Set.range fun a : Test Q c => j a.wave

variable [CompleteSpace H] {j : space Q →ₗᵢ[ℂ] H} {M : VonNeumannAlgebra H} {Ω : H}
    {ht : ∀ θ, MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure}
    {h : Cyclic M Ω} {h' : Cyclic M.commutant Ω}

theorem angles (he : AngleReach j (standard h h') ht) (c : ℝ) :
    Angles h h' (generators j c) := by
  rintro _ ⟨a,rfl⟩
  obtain ⟨b,hb,hg⟩ := interval a.good
  refine ⟨b,hb,fun s hs => ?_⟩
  obtain ⟨hv,hu⟩ := hg s hs
  exact ⟨_,basic (S := generators j c) ⟨a.turn ht hv,rfl⟩,a.reach ht hv hu he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Scalar
