module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Signed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Exterior
import Mathlib.Tactic.Positivity

/-! For the reference comparison at parameter zero the empty observation domain has only the empty graph. Its signed table is precisely the original field marginal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom

open Finset MeasureTheory Critical
open UniqueCFT.Report (Law)
open Network Network.Flow
open Acceleration.Support (Fiber)
open Scaling.Selection.Letter.Period.Magnetic.Placement (empty)
open Frontier.Letter.Pairing (complexity)
open scoped Classical

variable {B : Type} [Fintype B] {m : ℕ} {L : Experiment.Layout m}
    {κ : Type} {F : Frame κ} {u r c : ℝ}
    (P : Reference.Sensor (Field 2) B) (μ : FieldLaw 2)
attribute [local instance 2000] Frontier.Letter.Physical.indexDecidable Frontier.Letter.Physical.stopDecidable

theorem void_graph (w : Fiber F u r ∅) : w.val = empty := by
  rcases w with ⟨⟨n,x⟩,h⟩
  cases n with
  | zero =>
    have he : x = Fin.elim0 := funext fun i => Fin.elim0 i
    subst x
    rfl
  | succ n =>
    obtain ⟨y,hy,_⟩ := h.2.2 (0 : Fin (n+1))
    exact (notMem_empty y hy).elim

theorem signed_total (V : Finset Site) :
    ∑ x, |signedMass P μ V 1 x| = 1 := by
  have hp (x) : 0 ≤ signedMass P μ V 1 x :=
    integral_nonneg fun _ => mul_nonneg (Law.positive ..).le zero_le_one
  have he := signed_trial P (μ := μ) (V := V) (v := 1) (integrable_const (1:ℝ)) (fun _ => 1)
  simp only [Pi.one_apply,Law.mean_const,mul_one,integral_const,probReal_univ,one_smul] at he
  simpa only [fun x => abs_of_nonneg (hp x)] using he.symm

theorem signed_origin (A : Finset L.Index) (hc : 0 ≤ c) :
    Signed (A := A) (F := F) (u := u) (r := r) (X := ∅) P μ c
      (fun S _ => signedMass P μ (raw A S) 1) := by
  refine ⟨fun _ _ => measurable_const,?_,?_,fun _ _ _ => rfl⟩
  · intro S w
    have he : Flow.count empty.2 = 0 := Finset.sum_eq_zero fun i _ => Fin.elim0 i
    rw [signed_total,bareCost,void_graph,he,pow_zero,show empty.1 = 0 from rfl,pow_zero,one_mul]
  intro S w
  refine ⟨1,measurable_const,fun _ => ?_,fun _ => rfl⟩
  rw [Pi.one_apply,abs_one]
  exact Real.one_le_exp_iff.mpr (mul_nonneg hc (by unfold complexity; positivity))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom
end
