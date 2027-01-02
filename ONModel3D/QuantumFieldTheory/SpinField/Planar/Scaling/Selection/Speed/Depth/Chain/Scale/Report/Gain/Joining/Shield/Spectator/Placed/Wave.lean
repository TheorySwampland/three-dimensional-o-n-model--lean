module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Closure.Observation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Closure.Mode
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Result

/-! Sum the same exterior color polynomials on the true slot tensor and on each measured atom. The analytic input mass depends only on the fixed observer and the phase. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed

open Critical Network Network.Flow MeasureTheory Finset
open Precision
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (channels wave phase wave_le phase_le wave_moment)
open Letter.Period.Magnetic.Packing (cube)
open Network.Flow.Slot (Mass)
open Recovery.Strong.Magnetic (Window)
open QFTInfra.Foundation (Point)
open Closure (mode pairing)
open Stress.Shear.Net.Law (memLp_product)
open scoped Classical

variable {κ : Type} {F : Frame κ} {V : Finset Site} {O : Set (Point 2)}
    {k n : ℕ} {Δ σ : ℝ} {f : Window O} {μ : FieldLaw 2} {Z : Field 2 → ℝ}
    {g : Letter.Period.Magnetic.Initial.Layout F (3/8) (1/4)}
    {θ : Wide} {a : ℂ}

theorem parts (hm : FirstZero.RegularLaw μ) (hz : MemLp Z 2 μ.toMeasure)
    (f : Window O) (n : ℕ) :
    (∑ c : Fin n → Fin 2, pairing μ Z (Probe.part f.val c)) =
      ∫ ω, (ω f.val)^n * Z ω ∂μ.toMeasure := by
  have hp (c : Fin n → Fin 2) : MemLp (Probe.part f.val c) 2 μ.toMeasure :=
    memLp_product hm.products (fun j => componentTest (c j) (channels f.val (c j)))
  unfold pairing
  rw [← integral_finsetSum _ (fun c _ => show
    Integrable (fun ω => Probe.part f.val c ω * Z ω) μ.toMeasure from (hp c).integrable_mul hz)]
  exact integral_congr_ae (.of_forall fun ω => by
    dsimp only
    rw [← sum_mul,Probe.part_sum])

theorem series (hc : Span.Covers f V Δ k g)
    (hw : Letter.Period.Magnetic.Initial.Admissible F θ Δ)
    (hm : FirstZero.RegularLaw μ)
    (hσ : 0 < σ) (hΔ : 0 < Δ) (hu : 2*(Δ+2*σ)<3)
    (hl : Letter.Period.Magnetic.Placement.loss F θ.val ≤ σ)
    (ha : ‖a‖ ≤ 1) :
    ∃ M : Mass F (3/8), ∀ (L : Table.Map (Slot.Local F (3/8))) (Z : Field 2 → ℝ) (α : ℝ),
      MemLp Z 2 μ.toMeasure →
      (∀ n (c : Fin n → Fin 2),
        N.eval _ ((hc.print c).mass g hw) L = α * pairing μ Z (Probe.part f.val c)) →
      N.eval _ M L = α * pairing μ Z (mode f a) := by
  obtain ⟨Y,_,hy⟩ := g.initial θ hσ hΔ hu hl (fun j => ⇑(Probe.channel Δ k f.val j))
    (fun j => (Probe.channel Δ k f.val j).continuous) (Letter.Period.Magnetic.Initial.phase a) (Letter.Period.Magnetic.Initial.phase_le ha)
  refine ⟨Y Δ,fun L Z α hz he => ?_⟩
  have hy' := hy Δ (by simpa only [sub_self,abs_zero] using hσ.le) L
  refine hy'.unique (((wave_moment hm hz f.property.1 ha).mul_left α).congr_fun ?_)
  intro n
  have hh (c : Fin n → Fin 2) :
      (∫ x, g.reading θ (fun j => ⇑(Probe.channel Δ k f.val j)) Δ L c x
        ∂Measure.pi (fun _ => cube)) = α * pairing μ Z (Probe.part f.val c) :=
    ((hc.print c).eval g hw L).symm.trans (he n c)
  simp_rw [hh,← Finset.mul_sum,parts hm hz]
  exact mul_left_comm _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Placed
end
