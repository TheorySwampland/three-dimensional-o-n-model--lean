module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Tangent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Derivative

/-! The exact derivative preserves the entire space of bounded
local directions. The finite-difference approximation keeps its
local representative and zero total mass at every sample. -/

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

theorem Tangent.update (hv : Tangent μ a φ V)
    (hμ : ConformalLaw μ Δ) (ha : a ≤ 1/2) (hw : Inside W a)
    (he : Symmetry.Almost φ μ W) (hm : Margin K a)
    (hk : Symmetry.Compatible φ K) (hc : Symmetry.Cell K)
    (hp : ∃ κ > (0:ℝ), ∀ ω b, κ ≤ (W.law ω).mass b) :
    Tangent μ a φ (G Δ K W V) := by
  have hn : Near μ W 1 W := by simp [Near,Variation,signed]
  obtain ⟨t,ht,ht'⟩ := exists_seq_forall_of_frequently
    (hv.perturb hw (at_origin he) hn hp).frequently
  choose P hP hi _ _ using ht'
  have hd := direction Δ K W V ht P hP
  refine ⟨?_,hv.symmetry.update he hμ hk hc,?_,?_⟩
  · intro b
    let _ : MeasurableSpace (Field 2) := information (core a)
    apply measurable_of_tendsto_metrizable (f := fun n ω =>
      (t n)⁻¹ * signed (Sensor.step Δ K (P n)) (Sensor.step Δ K W) ω b)
    · exact fun n => (((hm.step ((hi n).tight ha) Δ) b).sub
        (hm.step (hw.tight ha) Δ b)).const_mul _
    exact tendsto_pi_nhds.mpr fun ω => hd ω b
  · intro ω
    refine tendsto_nhds_unique (tendsto_finsetSum _ fun b _ => hd ω b) ?_
    simp only [signed,← Finset.mul_sum,Finset.sum_sub_distrib,
      UniqueCFT.Report.Law.total,sub_self,mul_zero]
    exact tendsto_const_nhds
  obtain ⟨C,hC⟩ := hv.bounded
  refine ⟨2 * (Fintype.card ↥K.cell * C),fun ω => ?_⟩
  refine (variation_bound Δ K W V (by norm_num : (0:ℝ) ≤ 2)
    (fun _ x y _ => discrepancy (K.rule x) (K.rule y)) hv.centered ω).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    (Finset.sum_le_sum (s := Finset.univ) fun d : ↥K.cell => fun _ => hC (child Δ m ω d.val))

structure Contraction (μ : FieldLaw 2) (a : ℝ) (φ : Group3 →* Equiv.Perm A)
    (L : Module.End ℝ (Field 2 → A → ℝ)) : Prop where
  update : ∀ V, Tangent μ a φ V → Tangent μ a φ (L V)
  quadratic : ∀ V, Tangent μ a φ V →
    (∫ ω, Variation (L V) ω ^ 2 ∂μ.toMeasure) ≤
      (∫ ω, Variation V ω ^ 2 ∂μ.toMeasure)/4

theorem Trial.contraction (h : Trial μ Δ K φ U δ) (hμ : ConformalLaw μ Δ)
    (hA : Approximates μ a φ) (ha : a ≤ 1/2) (hw : Inside W a)
    (he : Symmetry.Almost φ μ W) (hm : Margin K a)
    (hk : Symmetry.Compatible φ K) (hc : Symmetry.Cell K)
    (hn : Near μ U δ W) (hp : ∃ κ > (0:ℝ), ∀ ω b, κ ≤ (W.law ω).mass b) :
    Contraction μ a φ (G Δ K W) :=
  ⟨fun _ hv => hv.update hμ ha hw he hm hk hc hp,
    fun _ hv => h.derivative hμ hA hw (at_origin he) hn hp hv⟩

variable {L : Module.End ℝ (Field 2 → A → ℝ)}

theorem Contraction.iterate (h : Contraction μ a φ L) (hv : Tangent μ a φ V) (n : ℕ) :
    Tangent μ a φ ((L ^ n) V) ∧
      (∫ ω, Variation ((L ^ n) V) ω ^ 2 ∂μ.toMeasure) ≤
        (∫ ω, Variation V ω ^ 2 ∂μ.toMeasure) / 4 ^ n := by
  induction n with
  | zero => simpa using hv
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp]
    exact ⟨h.update _ ih.1,(h.quadratic _ ih.1).trans
      ((div_le_div_of_nonneg_right ih.2 (by norm_num : (0:ℝ) ≤ 4)).trans_eq
        (by rw [div_div,pow_succ]))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field
end
