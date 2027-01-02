module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Projection.Scalar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Ordinary.Past
import Mathlib.Tactic.Positivity

/-! Recover bounds uniform in all degrees used by a finite composition.
The change of argument at a signed lag is charged by its measured
trajectory, including the zero-lag identity map. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection

open Filter Finset Meet Network
open WordJet PowerSeries
open Selection.Path Selection.Path.Series
open Lag.Panel (compositionPrice composition_nonneg)
open Recovery.Letter.Restart.Symmetry (Group3)
open scoped Classical Topology

variable {X κ : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {F : Flow.Frame κ} {k L : ℕ} {A E : ℝ}

open Meet.Weight (actual)
open Meet.Trajectory (layer mild_sum mild_prod)
open Meet.Resolvent (Sequence)

variable {g : Filter ℕ} {w J : ℕ → ℝ}
    {p : Family ℕ X (Table.Map F.Tone)}
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {R : Family ℕ X (Sequence (X × (Y →L[ℝ] ℝ)))}

omit [FiniteDimensional ℝ X] in
theorem controlled (hp : BoundedCoeff g p) (hr : Respects g (actual w J) F p) (k L : ℕ) :
    ∃ A ≥ (1:ℝ), ∃ c > (0:ℝ), ∀ᶠ s in g,
      Control F k L A (3*Real.exp (-c*actual w J s)) (p s) := by
  obtain ⟨c,hc,h⟩ := hr L k
  choose C hC h' using fun i => (hp i).exists_pos
  refine ⟨1 + ∑ i ∈ range (k+1), C i,le_add_of_nonneg_right
    (sum_nonneg fun i _ => (hC i).le),c,hc,?_⟩
  filter_upwards [h,(eventually_all_finset (range (k+1))).mpr
    (fun i _ => (h' i).bound)] with s hs hu i hi x hx t
  refine ⟨?_,fun a ht => hs i hi x hx a t ht⟩
  have hm := mem_range_succ_iff.mpr hi
  have ht := hu i hm
  rw [norm_one,mul_one] at ht
  exact (Table.norm_eval_le _ _).trans ((Lag.Panel.unit_input _ hx).trans
    (ht.trans ((single_le_sum (f := C) (fun j _ => (hC j).le) hm).trans
      (le_add_of_nonneg_left zero_le_one))))

theorem composition_mild (hR : Meet.Trajectory.Growth g (fun s => layer (R s))) (i : ℕ) :
    Meet.Trajectory.Mild g (fun s t => compositionPrice (Lag.Ordinary.argument R s t) i) := by
  have h := Lag.Ordinary.argument_growth hR
  refine mild_sum (S := univ) (z := fun c : Composition i => fun s t =>
    ‖(Arm.sample X c.length).restore‖ * ∏ r, ‖Lag.Ordinary.argument R s t (c.blocksFun r)‖) ?_
  intro c _
  exact (Meet.Trajectory.Mild.const _ _).mul (mild_prod (S := univ)
    (z := fun r s t => ‖Lag.Ordinary.argument R s t (c.blocksFun r)‖)
    (fun _ _ => (h _).norm))

theorem composition_price (hR : Meet.Trajectory.Growth g (fun s => layer (R s))) (k : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ᶠ s in g, ∀ t : ℤ, ∀ i ≤ k,
      compositionPrice (Lag.Ordinary.argument R s t) i ≤ C * Real.exp t.natAbs := by
  have h := mild_sum (S := range (k+1)) (z := fun i s t =>
    compositionPrice (Lag.Ordinary.argument R s t) i) (fun i _ => composition_mild hR i)
  obtain ⟨C,hC,h⟩ := h 1 one_pos
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with s hs t i hi
  have ht := hs t
  rw [Meet.Green.discount,one_mul] at ht
  exact (single_le_sum (f := compositionPrice (Lag.Ordinary.argument R s t))
    (fun j _ => composition_nonneg _ j) (mem_range_succ_iff.mpr hi)).trans
    ((Real.le_norm_self _).trans ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Projection
end
