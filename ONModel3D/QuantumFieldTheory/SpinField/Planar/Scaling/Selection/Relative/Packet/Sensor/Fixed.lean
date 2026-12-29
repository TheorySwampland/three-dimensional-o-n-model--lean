module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Sensor.Fixed.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Sensor

/-! The step and every finite cylinder are continuous along almost
sure limits. Normalized dilation and translation preserve the same hidden
field measure, so these limits give a fixed reader realizing the table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Sensor

open Stress Reference MeasureTheory UniqueCFT.Report Filter QFTInfra.Foundation
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Topology Classical ENNReal

variable {A : Type} [Fintype A] {μ : FieldLaw 2} {m : ℕ} {Δ : ℝ} {K : Channel (width m) A}

def Approaches (μ : FieldLaw 2) (X : ℕ → Reader A) (W : Reader A) : Prop :=
  ∀ᵐ ω ∂μ.toMeasure, ∀ a, Tendsto (fun n => ((X n).law ω).mass a) atTop (𝓝 ((W.law ω).mass a))

variable {X : ℕ → Reader A} {W : Reader A}

theorem Approaches.shift (h : Approaches μ X W) (hμ : ConformalLaw μ Δ) (i : Site) :
    ∀ᵐ ω ∂μ.toMeasure, ∀ a, Tendsto (fun n => ((X n).sensor.read ω i).mass a) atTop
      (𝓝 ((W.sensor.read ω i).mass a)) :=
  (Meet.Restart.preserving hμ i).quasiMeasurePreserving.ae h

theorem Approaches.step_limit (h : Approaches μ X W) (hμ : ConformalLaw μ Δ)
    (K : Channel (width m) A) : Approaches μ (fun n => step Δ K (X n)) (step Δ K W) := by
  have ht := ae_all_iff.mpr fun j : ↥K.cell =>
    (preserving hμ m).quasiMeasurePreserving.ae (h.shift hμ j.val)
  filter_upwards [ht] with ω hω
  intro a
  simp only [step,Law.bind_mass,Law.mean,Law.array]
  exact tendsto_finsetSum _ fun x _ =>
    (tendsto_finsetProd _ fun j _ => hω j (x j)).mul_const _

theorem Approaches.equal {V : Reader A} (h : Approaches μ X W)
    (g : Approaches μ (fun n => X (n+1)) V) : ∀ᵐ ω ∂μ.toMeasure, W.law ω = V.law ω := by
  filter_upwards [h,g] with ω hw hv
  ext a
  exact tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).mpr (hw a)) (hv a)

variable [MeasurableSpace A] [MeasurableSingletonClass A]

theorem Approaches.entries_limit (h : Approaches μ X W) (hμ : ConformalLaw μ Δ)
    (V : Finset Site) (x : ↥V → A) :
    Tendsto (fun n => entries ((X n).sensor.draw μ) V x) atTop
      (𝓝 (entries (W.sensor.draw μ) V x)) := by
  simp only [Reference.Sensor.draw_entries]
  refine tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ))
    (fun n => (Finset.measurable_prod _ fun i _ =>
      (X n).sensor.measurable i.val (x i)).aestronglyMeasurable)
    (integrable_const _) (fun n => .of_forall fun ω => ?_) ?_
  · let p := Law.array (fun i : ↥V => (X n).sensor.read ω i.val)
    change ‖p.mass x‖ ≤ 1
    rw [Real.norm_of_nonneg (p.positive x).le]
    exact p.le_one x
  filter_upwards [ae_all_iff.mpr (fun i : ↥V => h.shift hμ i.val)] with ω hω
  exact tendsto_finsetProd _ fun i _ => hω i (x i)

theorem fixed (hμ : ConformalLaw μ Δ) (hc : Meet.Mixing.Interior K) (U : Reader A)
    {q : Letters A}
    (h : ∀ a : A, Summable fun n : ℕ => ∫ ω, |(((step Δ K)^[n+2] U).law ω).mass a -
      (((step Δ K)^[n+1] U).law ω).mass a| ∂μ.toMeasure)
    (hq : ∀ V x, Tendsto (fun n => entries (K.push^[n] (U.sensor.draw μ)) V x) atTop
      (𝓝 (entries q V x))) :
    ∃ W : Reader A,
      (∀ᵐ ω ∂μ.toMeasure, ∀ a, Tendsto (fun n => (((step Δ K)^[n] U).law ω).mass a)
        atTop (𝓝 ((W.law ω).mass a))) ∧
      (∀ᵐ ω ∂μ.toMeasure, W.law ω = (step Δ K W).law ω) ∧
      W.sensor.draw μ = q ∧
      (∃ κ > (0:ℝ), ∀ ω a, κ ≤ (W.law ω).mass a) ∧
      ∀ M : MeasurableSpace (Field 2),
        (∀ (n : ℕ) (a : A), Measurable[M] fun ω => (((step Δ K)^[n+1] U).law ω).mass a) →
          ∀ a, Measurable[M] fun ω => (W.law ω).mass a := by
  let X (n : ℕ) := (step Δ K)^[n] U
  let _ : Nonempty A := (U.law 0).nonempty
  obtain ⟨κ,hκ,hk⟩ := K.positive
  have hl (n : ℕ) (ω : Field 2) (a : A) : κ ≤ ((X (n+1)).law ω).mass a := by
    rw [show X (n+1) = step Δ K (X n) from Function.iterate_succ_apply' _ _ _]
    exact Law.bind_lower _ K.rule hk a
  obtain ⟨W,hw,hp,hm⟩ := limit X h hκ hl
  change Approaches μ X W at hw
  refine ⟨W,hw,hw.equal ?_,?_,⟨κ,hκ,hp⟩,hm⟩
  · simpa only [X,Function.iterate_succ_apply'] using hw.step_limit hμ K
  have he (n) : (X n).sensor.draw μ = K.push^[n] (U.sensor.draw μ) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [show X (n+1) = step Δ K (X n) from Function.iterate_succ_apply' _ _ _,
        push hc hμ,ih,Function.iterate_succ_apply']
  apply entries_injective
  funext V x
  apply tendsto_nhds_unique (hw.entries_limit hμ V x)
  simp_rw [he]
  exact hq V x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Sensor
end
