module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Root
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Shift.Cost

/-! For each fine position use a different translate of the same
exterior pairing. Finite summation gives one signed row for the entire
box, shared by every observation containing its center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus

open Reference MeasureTheory Meet.Reading
open Finset
open scoped Classical

open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Meet Stress Critical Recovery.Smooth.Exterior StatisticalMechanics
open Planar.Recovery.Strong.Magnetic (info)

open Recovery.Layer.Match.Stair (point)
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)
open QFTInfra.Foundation
open scoped ENNReal

variable {A : Type} [Fintype A] {μ : FieldLaw 2} {Δ : ℝ}
    {X Y : Field 2 → ℝ} {r R : Spacing} {W : Reader A} {a u : ℝ}

theorem shift (hμ : ConformalLaw μ Δ) (hw : Inside W a) (ha : 0 < a)
    (hu : a + 2*R.val < u) (hub : u < 1/2)
    (hs : Recovery.Separation.Conditional μ (within 0 R.val) (beyond 0 R.val) (band 0 R.val))
    (hX : Local r X) (hy : Prediction μ R X Y) (n : ℕ) :
    ∃ V : Field 2 → A → ℝ,
      (∀ b, Measurable[information (core u)] fun ω => V ω b) ∧
      (∀ ω, ∑ b, V ω b = 0) ∧
      (∃ B, ∀ ω, Variation V ω ≤ B) ∧
      (∀ p : ℕ, 0 < p → lpNorm (Variation V) p μ.toMeasure ≤
        4*(width n:ℝ)^3 * lpNorm X p μ.toMeasure) ∧
      ∀ (S : Finset Site) (hs : 0 ∈ S) (w : ↥S → A),
        (∫ ω, tiled n X ω * probability W S w ω ∂μ.toMeasure) =
          ∫ ω, tiled n Y ω * probability W S w ω + inserted W V S hs w ω ∂μ.toMeasure := by
  obtain ⟨B,hB⟩ := hX.bounded
  obtain ⟨C,hC⟩ := hy.bounded
  let P (i : ↥(box n)) := move (point n i.val)
  have hh (i : ↥(box n)) := root ha hu hub R.property (point_half i) hw
    (move_within (point n i.val) hy.inside) (move_band (point n i.val) hy.annular)
    ⟨B,fun ω => hB (P i ω)⟩ ⟨C,fun ω => hC (P i ω)⟩
    (move_pair hμ (point n i.val) (hy.remote hX hs))
  choose V hV hz hv he using hh
  have hc (i : ↥(box n)) (ω : Field 2) : Variation (V i) ω ≤ 2*(B+C) :=
    (hv i ω).trans (mul_le_mul_of_nonneg_left ((abs_sub ..).trans
      (add_le_add (hB _) (hC _))) two_pos.le)
  refine ⟨∑ i, V i,?_,?_,?_,shift_cost hμ hX hy V hv,?_⟩
  · intro b
    let _ : MeasurableSpace (Field 2) := information (core u)
    simp only [Finset.sum_apply]
    exact Finset.measurable_sum _ fun i _ => hV i b
  · intro ω
    simp only [Finset.sum_apply]
    rw [sum_comm]
    exact sum_eq_zero fun i _ => hz i ω
  · exact ⟨∑ _ : ↥(box n), 2*(B+C),fun ω =>
      (variation_sum V ω).trans (sum_le_sum fun i _ => hc i ω)⟩
  intro S hs' w
  have hx (i : ↥(box n)) : Integrable (fun ω => X (P i ω) * probability W S w ω)
      μ.toMeasure :=
    Root.integrable μ W (hX.measurable.comp (measurable_move (point n i.val)))
      ⟨B,fun ω => hB _⟩ S w univ
  have ht (i : ↥(box n)) : Integrable (fun ω =>
      Y (P i ω) * probability W S w ω + inserted W (V i) S hs' w ω) μ.toMeasure := by
    have hb : ∃ D, ∀ ω, |(Y ∘ P i) ω| ≤ D ∧ Variation (V i) ω ≤ D :=
      ⟨max C (2*(B+C)),fun ω => ⟨(hC _).trans (le_max_left _ _),
        (hc i ω).trans (le_max_right _ _)⟩⟩
    exact (Push.score_integrable μ W (hy.local.measurable.comp (measurable_move (point n i.val)))
      (fun b => (hV i b).mono (information_le _) le_rfl) hb S w).congr
        (.of_forall (Push.score_origin W _ (V i) S hs' w))
  have hl := congrArg (fun v : ↥(box n) → ℝ => ∑ i, v i) (funext fun i => he i S hs' w)
  change (∑ i : ↥(box n), ∫ ω, X (P i ω) * probability W S w ω ∂μ.toMeasure) =
    ∑ i : ↥(box n), ∫ ω, Y (P i ω) * probability W S w ω +
      inserted W (V i) S hs' w ω ∂μ.toMeasure at hl
  rw [← integral_finsetSum _ (fun i _ => hx i),← integral_finsetSum _ (fun i _ => ht i)] at hl
  simp only [tiled,sum_mul]
  refine hl.trans (integral_congr_ae (.of_forall fun ω => ?_))
  simp only [inserted,Finset.sum_apply,Finset.sum_add_distrib,Finset.sum_mul,P]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus
end
