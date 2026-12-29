module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Symmetry.Average.Scalar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Symmetry.Average.Report
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Model
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Forced
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Forced

/-! Field terms in the summed report are bounded at each fixed
depth. Neither the bound nor the number of words is used in the
moment estimate for the projected insertion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus

open Critical MeasureTheory Reference
open Meet.Restart.Tagged.Omit (transform internal measurable_rotate)
open Recovery.Smooth.Exterior (core information information_le)
open Recovery.Letter.Restart.Symmetry (Group3)
open Equator.Rigid (normalizedLaw)
open scoped ENNReal Classical

structure Bounded (H : Field 2 → ℝ) : Prop where
  measurable : Measurable H
  bound : ∃ B, ∀ ω, |H ω| ≤ B

variable {A : Type} [Fintype A] {μ Q : FieldLaw 2} {Δ a : ℝ}
    {φ : Group3 →* Equiv.Perm A} {V V' : Field 2 → A → ℝ} {X Y : Field 2 → ℝ}
    {r : Spacing} {m : ℕ}

theorem Bounded.mem (h : Bounded X) (μ : FieldLaw 2) (p : ℝ≥0∞) : MemLp X p μ.toMeasure := by
  obtain ⟨B,hB⟩ := h.bound
  exact MemLp.of_bound h.measurable.aestronglyMeasurable B
    (.of_forall fun ω => (Real.norm_eq_abs _).trans_le (hB ω))

theorem Bounded.sub (hx : Bounded X) (hy : Bounded Y) : Bounded (X - Y) := by
  obtain ⟨B,hB⟩ := hx.bound
  obtain ⟨C,hC⟩ := hy.bound
  exact ⟨hx.measurable.sub hy.measurable,B+C,
    fun ω => (abs_sub _ _).trans (add_le_add (hB ω) (hC ω))⟩

theorem measurable_transform (g : Group3) : Measurable (transform g) :=
  ((internal g.2).precomp ℝ).continuous.measurable.comp (measurable_rotate g.1)

theorem Bounded.scalar (hx : Bounded X) : Bounded (Field.Symmetry.scalar X) := by
  obtain ⟨B,hB⟩ := hx.bound
  let d := (Fintype.card Group3:ℝ)
  refine ⟨?_,|d⁻¹| * ∑ _ : Group3, B,fun ω => ?_⟩
  · exact (Finset.measurable_sum _ fun g _ =>
      hx.measurable.comp (measurable_transform g)).const_mul _
  rw [Field.Symmetry.scalar,abs_mul]
  exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun _ _ => hB _)) (abs_nonneg _)

theorem scalar_sub (X Y : Field 2 → ℝ) :
    Field.Symmetry.scalar (X-Y) = Field.Symmetry.scalar X - Field.Symmetry.scalar Y := by
  funext ω
  simp only [Field.Symmetry.scalar,Pi.sub_apply,Finset.sum_sub_distrib,mul_sub]

theorem Local.tiled (hx : Local r X) (n : ℕ) : Bounded (Annulus.tiled n X) := by
  obtain ⟨B,hB⟩ := hx.bounded
  refine ⟨Finset.measurable_sum _ (fun i _ => hx.measurable.comp (measurable_move _)),
    ∑ _ : ↥(box n), B,fun ω => ?_⟩
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun _ _ => hB _)

theorem Bounded.pair (hx : Bounded X) (hv : Tangent μ a φ V) :
    ∃ B, ∀ ω, |X ω| ≤ B ∧ Variation V ω ≤ B := by
  obtain ⟨B,hB⟩ := hx.bound
  obtain ⟨C,hC⟩ := hv.bounded
  exact ⟨max B C,fun ω => ⟨(hB _).trans (le_max_left _ _),(hC _).trans (le_max_right _ _)⟩⟩

theorem component_mem (h : ∀ b, Measurable fun ω => V ω b)
    (hb : ∃ B, ∀ ω, Variation V ω ≤ B) (μ : FieldLaw 2) (p : ℝ≥0∞) (b : A) :
    MemLp (fun ω => V ω b) p μ.toMeasure := by
  obtain ⟨C,hC⟩ := hb
  refine MemLp.of_bound (h b).aestronglyMeasurable C (.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs]
  exact (Finset.single_le_sum (f := fun a => |V ω a|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ b)).trans (hC _)

theorem add_tangent (h : Tangent μ a φ V) (h' : Tangent μ a φ V') :
    Tangent μ a φ (V+V') := plus h h'

theorem variation_cost (h : Tangent μ a φ V) (h' : Tangent μ a φ V') {p : ℕ} (hp : 2 ≤ p) :
    lpNorm (Variation (V+V')) p μ.toMeasure ≤
      lpNorm (Variation V) p μ.toMeasure + lpNorm (Variation V') p μ.toMeasure :=
  cost_add h h' hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Annulus
end
