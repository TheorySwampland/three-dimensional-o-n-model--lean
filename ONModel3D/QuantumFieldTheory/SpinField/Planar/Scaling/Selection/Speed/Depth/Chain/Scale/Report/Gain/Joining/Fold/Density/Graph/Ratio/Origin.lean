module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Ratio.Charge
import Mathlib.Tactic.Positivity

/-! The constant term of each shifted gauge reading is the corresponding coordinate of the moved table. Its nonzero reference limit controls all retained inverse constants at once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Ratio

open Critical Network Filter Reference PowerSeries WordJet
open Meet (PositiveScale depth window)
open Selection.Path Selection.Path.Series Meet.Resolvent
open Network.Flow (Frame Wide)
open Network.Flow.Mark (Book)
open Real (exp)
open scoped Classical Topology

variable {κ A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : Frame κ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {mark : Fin 2 → A → ℝ} {U : ℤ → Expansion ℕ A X}
    {o : F.Tables} {u : Wide}
    {R : Selection.Path.Series.Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))}
    {p : Selection.Path.Series.Family ℕ X (Table.Map F.Tone)}
    {s k n j m : ℕ} {a : ℤ} {x : X} {l : Filter ℕ} {w : ℕ → ℝ}

open Reconcile.Projection (ShortRange)
open Actual.Ancestor.Shift.Scale (Bounded)
open Meet.Trajectory (layer)
open Network.Flow (Fit)
open Finset
variable {B G : ℝ} {J : ℕ → ℝ}

theorem value {V : Flow.Family → ℝ} (hV : Flow.Steady F.cost F.period_pos o V)
    (hf : Fit F) (hp : ∃ z : ℤ, F.ends.unit.val = F.period^z) (u : Wide) (m : ℕ) (i : Fin 2) :
    Layer.load F u.val (tone hf hp m i) * F.slice o u.width (tone hf hp m i) =
      V (F.gaugePair m i) := by
  have ht := belongs hf hp m i
  have hn : (F.gaugePair m i).1 ≠ 0 := by
    have h := Flow.label_nonempty (tone hf hp m i).val
    rw [ht] at h
    exact h
  conv_rhs => rw [← hV u,← F.put_slice o u.width,Flow.value,ite_eq_right hn,← ht,
    Flow.out_apply,F.put_apply]
  rw [Reconcile.Projection.label_load u.val ht]
  rfl

theorem origin_eq (hf : Fit F) (hp : ∃ z : ℤ, F.ends.unit.val = F.period^z)
    (o : F.Tables) (u : Wide)
    (R : Selection.Path.Series.Family ℕ X (Sequence (X × (E →L[ℝ] ℝ))))
    (p : Selection.Path.Series.Family ℕ X (Table.Map F.Tone))
    (s n : ℕ) (x : X) (a : ℤ) (m : ℕ) (i : Fin 2) :
    constantCoeff (Read.word o u R p s n x a (F.gaugePair m i)) =
      Layer.load F u.val (tone hf hp m i) * origin (p (Depth.move a s)) (tone hf hp m i) := by
  rw [← coeff_zero_eq_constantCoeff_apply,Read.coordinate o u R p s n x a (Nat.zero_le n)
    (belongs hf hp m i),initial hf,zero_add,
    show (fun _ : Fin 0 => x) = (fun _ => (0:X)) from funext fun k => Fin.elim0 k]
  change Layer.load _ _ _ * origin (Lag.Clock.signed R p a s) _ = _
  rw [Lag.Clock.signed,origin_comp]

theorem denominator {V : Flow.Family → ℝ} (hV : Flow.Steady F.cost F.period_pos o V)
    (hf : Fit F) (hp : ∃ z : ℤ, F.ends.unit.val = F.period^z)
    (hw : PositiveScale l w) (hJ : Depth.Common l w J)
    (ho : Tendsto (fun s => origin (p s)) l (𝓝 (F.slice o u.width)))
    (hn : V (F.gaugePair m 1) ≠ 0)
    (R : Selection.Path.Series.Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))) (B : ℝ) :
    ∃ C ≥ (0:ℝ), ∀ᶠ s in l, ∀ a : ℤ, |(a:ℝ)| ≤ B*window w s →
      ∀ x : X, ∀ n : ℕ,
        let y := Read.word o u R p s n x a (F.gaugePair m 1)
        constantCoeff y ≠ 0 ∧ |(constantCoeff y)⁻¹| ≤ C := by
  let t := tone hf hp m 1
  have h : Tendsto (fun s => Layer.load F u.val t * origin (p s) t) l
      (𝓝 (V (F.gaugePair m 1))) := by
    rw [← value hV hf hp u]
    exact tendsto_const_nhds.mul (((Table.eval t).continuous.tendsto _).comp ho)
  have ht := (h.inv₀ hn).abs.eventually (gt_mem_nhds (lt_add_one _))
  have hh := (h.eventually_ne hn).and ht
  refine ⟨|(V (F.gaugePair m 1))⁻¹|+1,by positivity,?_⟩
  filter_upwards [hw.large,(short hw B).move hw hJ hh] with s hs he a ha x n
  dsimp only
  rw [origin_eq hf hp]
  exact ⟨(he a (within hs ha)).1,(he a (within hs ha)).2.le⟩

theorem reference_ne [Fintype κ] {K : Critical.Interaction.Kernel 2} {Δ : ℝ} {q : Mobius.Table.Kit κ}
    (hf : Fit F) (hs : Mobius.Table.Sound K Δ q F.protect F.ratio.val)
    (hp : Critical.Interaction.UnitTwoPoint K Δ) (m : ℕ) :
    Flow.reference K Δ q F.protect F.ratio.val (F.gaugePair m 1) ≠ 0 := by
  rw [Flow.Frame.gaugePair_value hf hs hp]
  exact (mul_pos (Real.rpow_pos_of_pos (Subtype.property _) _)
    (Real.rpow_pos_of_pos F.ends.unit.property _)).ne'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Ratio
end
