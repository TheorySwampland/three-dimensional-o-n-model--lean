module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Continuity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Derivative.Gateaux
import Mathlib.Tactic.Linarith

/-! Bounded, centered perturbations of the strictly positive
field reader give true probability tables in the same neighborhood.
The physical quadratic estimate thus differentiates in every such
direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field

open Reference MeasureTheory Filter Stress Recovery.Smooth.Exterior
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Topology

variable {A : Type} [Fintype A] {μ : FieldLaw 2} {m : ℕ}
    {Δ a δ : ℝ} {φ : Group3 →* Equiv.Perm A} {K : Channel (width m) A}
    {W U : Reader A} {V : Field 2 → A → ℝ}

structure Tangent (μ : FieldLaw 2) (a : ℝ) (φ : Group3 →* Equiv.Perm A)
    (V : Field 2 → A → ℝ) : Prop where
  inside : ∀ b, Measurable[information (core a)] fun ω => V ω b
  symmetry : Symmetry.Direction φ μ V
  centered : ∀ ω, ∑ b, V ω b = 0
  bounded : ∃ C, ∀ ω, Variation V ω ≤ C

theorem Tangent.measurable (hv : Tangent μ a φ V) (b : A) : Measurable fun ω => V ω b :=
  (hv.inside b).mono (information_le _) le_rfl

theorem discrepancy_integrable (μ : FieldLaw 2) (P Q : Reader A) :
    Integrable (Variation (signed P Q)) μ.toMeasure := by
  have hm : Measurable (Variation (signed P Q)) :=
    Finset.measurable_sum _ fun b _ => ((P.measurable b).sub (Q.measurable b)).abs
  refine (integrable_const (2:ℝ)).mono' hm.aestronglyMeasurable (.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (variation_nonneg _ _)]
  exact discrepancy _ _

theorem Tangent.perturb (hv : Tangent μ a φ V) (hw : Inside W a)
    (he : Symmetry.Direction φ μ (masses W)) (hn : Near μ U δ W)
    (hp : ∃ κ > (0:ℝ), ∀ ω b, κ ≤ (W.law ω).mass b) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∃ P : Reader A, signed P W = t • V ∧ Inside P a ∧
      Symmetry.Direction φ μ (masses P) ∧ Near μ U δ P := by
  obtain ⟨C,hC⟩ := hv.bounded
  obtain ⟨κ,hκ,hp⟩ := hp
  let Z := ∫ ω, Variation (signed W U) ω ∂μ.toMeasure
  have ht : Tendsto (fun t : ℝ => |t| * C) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from
      tendsto_id.mono_left nhdsWithin_le_nhds).abs.mul_const C
  filter_upwards [ht.eventually_lt_const hκ,ht.eventually_lt_const
    (sub_pos.mpr (show Z < δ from hn))] with t ht ht'
  have hpos (ω b) : 0 < (W.law ω).mass b + t * V ω b := by
    have hb : |V ω b| ≤ Variation V ω :=
      Finset.single_le_sum (f := fun j => |V ω j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ b)
    have hl : |t * V ω b| < κ := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (hb.trans (hC _)) (abs_nonneg t)).trans_lt ht
    linarith only [hp ω b,(abs_lt.mp hl).1]
  let P : Reader A := {
    law ω := {
      mass b := (W.law ω).mass b + t * V ω b
      positive := hpos ω
      total := by rw [Finset.sum_add_distrib,← Finset.mul_sum,hv.centered,mul_zero,
        add_zero,(W.law ω).total] }
    measurable b := (W.measurable b).add ((hv.measurable b).const_mul _) }
  have hs : signed P W = t • V := by
    funext ω b
    exact add_sub_cancel_left _ _
  refine ⟨P,hs,fun b => (hw b).add ((hv.inside b).const_mul _),?_,?_⟩
  · filter_upwards [he,hv.symmetry] with ω hw' hv'
    exact fun g b => congrArg₂ (· + ·) (hw' g b) (congrArg (t * ·) (hv' g b))
  have hh (ω) : Variation (signed P U) ω ≤ |t| * C + Variation (signed W U) ω := by
    have hh' : Variation (signed P U) ω ≤
        Variation (signed P W) ω + Variation (signed W U) ω := by
      rw [Variation,Variation,Variation,← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun b _ => abs_sub_le _ ((W.law ω).mass b) _
    rw [hs,variation_smul] at hh'
    exact hh'.trans (add_le_add_left (mul_le_mul_of_nonneg_left (hC _) (abs_nonneg _)) _)
  have hi := discrepancy_integrable μ W U
  refine (integral_mono (discrepancy_integrable μ P U)
    ((integrable_const _).fun_add hi) hh).trans_lt ?_
  rw [integral_add (integrable_const _) hi,integral_const,probReal_univ,one_smul]
  exact lt_sub_iff_add_lt.mp ht'

theorem Trial.derivative (h : Trial μ Δ K φ U δ) (hμ : ConformalLaw μ Δ)
    (ha : Approximates μ a φ) (hw : Inside W a)
    (he : Symmetry.Direction φ μ (masses W)) (hn : Near μ U δ W)
    (hp : ∃ κ > (0:ℝ), ∀ ω b, κ ≤ (W.law ω).mass b)
    (hv : Tangent μ a φ V) :
    (∫ ω, Variation (G Δ K W V) ω ^ 2 ∂μ.toMeasure) ≤
      (∫ ω, Variation V ω ^ 2 ∂μ.toMeasure)/4 := by
  refine gateaux Δ K W V hv.measurable hv.bounded ?_
  filter_upwards [hv.perturb hw he hn hp] with t ⟨P,hP,hi,hf,hm⟩
  exact ⟨P,hP,h.contract hμ ha hi hw hf he hm hn⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field
end
