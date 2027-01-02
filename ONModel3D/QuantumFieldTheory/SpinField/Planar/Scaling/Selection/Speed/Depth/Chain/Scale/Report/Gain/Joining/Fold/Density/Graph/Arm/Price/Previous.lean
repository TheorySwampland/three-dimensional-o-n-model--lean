module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Endpoint.Pattern
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Arm.Price.Access
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Arm.Price.Window

/-! The previously measured family may be empty. In the nonempty
case both the entire open state and its final reading are preserved
by agreement on the expanded original slots. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Limb.Match

open Network Network.Flow WordJet
open Flow.Mark (Book Space)
open QFTInfra.Foundation (Point)
open Reconcile.Endpoint (length)
open Exterior.Measured (state_one)
open scoped Classical

variable {κ : Type} [Fintype κ] [DecidableEq κ] {F : Frame κ} {b : Book κ} {t₀ : F.Tone}
    {L : Space Direction →ₗ[Direction] Direction} {O : Multiset Flow.Mark.Leg → Prop}
    {k Q P : ℕ} {A B Z : ℝ} {z : Point 2} {a : ℤ}
    {f : Flow.Family → Direction} {v : Flow.Family}

theorem previous (h : Access t₀ b L O P z a B k Z f)
    (hs : Previous t₀ b O Q z a A v) (hP : Q+2*length F ≤ P) (hf : Fit F)
    (hA : 2 ≤ A) (hB : reserve F * A ≤ B) :
    testNorm k 1 (observation b F L v - f v) ≤ Z := by
  have hAB := (le_mul_of_one_le_left (zero_le_two.trans hA) (reserve_one F)).trans hB
  have he (hv : v.1 ≠ 0) : ∃ t, Measure.Scope t₀ t z a v B := by
    obtain ⟨t,_,_,ht,_⟩ := hs hv
    exact ⟨t,widen ht hAB⟩
  obtain ⟨L',ha,hr⟩ := h v he
  suffices observation b F L' v = observation b F L v from this ▸ hr
  by_cases hv : v.1 = 0
  · rw [Flow.Joint.Density.vacant_eq hv,observation,observation,
      state_one b _ _ hf,state_one b _ _ hf]
    exact ha.read (Measure.supported_one O)
  obtain ⟨t,ε,j,ht,hv',hc⟩ := hs hv
  have hx := ha.extend hP
  obtain ⟨hu,hd⟩ := hc.actual hf ht.label hv' hx
  exact (congrArg L' hu).trans (hx.read hd)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Limb.Match
end
