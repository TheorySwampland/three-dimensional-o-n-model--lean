module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact.Record.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact.Record.Variance
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact.Square
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The normalized square means of smooth sums contract at a block
size chosen using only the limiting model and the moment bounds. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact

open MeasureTheory StatisticalMechanics NonGaussian Reference
open Critical (RealTest)
open Filter Finset
open Letter.Packet.Field (Model)
open Letter.Packet.Field.Low (Outer)
open Recovery.Letter (Sensor)
open scoped Topology
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω}

private theorem blurred_limit (hν : IsFreeBoundaryState betaChi ν) {l : Filter ℕ}
    {L : ℕ → ℕ} {D : ℕ → ℝ} {C : Site → ℝ}
    (hC : ∀ e, Tendsto (fun i => (D i^2)⁻¹*lag ν (L i) e) l (𝓝 (C e))) (n : ℕ) :
    Tendsto (fun i => (D i^2)⁻¹*∫ σ, blurred ν n (L i) σ ^ 2 ∂ν.toMeasure) l
      (𝓝 (∑ a : Quad n, ∑ b : Quad n, (((box n).card:ℝ)^6)⁻¹ * C (place b - place a))) := by
  have h := tendsto_finsetSum (univ : Finset (Quad n)) fun a _ =>
    tendsto_finsetSum (univ : Finset (Quad n)) fun b _ =>
      (hC (place b - place a)).const_mul ((((box n).card:ℝ)^6)⁻¹)
  refine h.congr fun i => ?_
  rw [blurred_square hν,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun b _ => by ring

/-- First choose the number of cells, then take a limit of readings
with the given model. The bound on the number of cells is common to
all such sequences. -/
theorem sequence_square (hν : IsFreeBoundaryState betaChi ν) {S : LatticeFamily} {q : RealTest}
    (hS : IsRawField S) (hq : q ≠ 0) : ∃ δ₀ > (0:ℝ),
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
      {Q : FieldLaw 2} {Δ : ℝ} {b : ℕ} (_ : Q ∈ clusterLaws ν S q) (v : Model Q Δ b A) (_ : Outer v)
      (M : ℕ → ℝ) (ε : ℝ), 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∀ {κ δ : ℝ} {l : Ultrafilter ℕ} {L : ℕ → ℕ} {D : ℕ → ℝ} {p : ℕ → Letters A} {P : ∀ i, Sensor A 0 (L i)},
      Sequence ν v κ δ M l L D p P → δ ≤ δ₀ → ∀ᶠ i in (l : Filter ℕ),
        (∫ σ, blurred ν n (L i) σ ^ 2 ∂ν.toMeasure) ≤ ε * D i^2 := by
  obtain ⟨δ₀,hδ₀,hlim⟩ := covariance_limit hν hS hq
  refine ⟨δ₀,hδ₀,?_⟩
  intro A _ _ _ _ Q Δ b hQ v hv M ε hε
  obtain ⟨α,hα,B,_,hlim⟩ := hlim hQ v hv M
  obtain ⟨s,hs,hs'⟩ := exists_between (lt_min one_pos (by linarith only [hα] : 0 < 2*α-6))
  obtain ⟨K,_,hsq⟩ := smooth_square hs (lt_min_iff.mp hs').1 (lt_min_iff.mp hs').2
  have ht : Tendsto (fun n : ℕ => K*B*(2*n+1)^(-s)) atTop (𝓝 0) := by
    have h : Tendsto (fun n : ℕ => 2*(n:ℝ)+1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)
    simpa only [Function.comp_def,mul_zero] using ((tendsto_rpow_neg_atTop hs).comp h).const_mul (K*B)
  filter_upwards [ht.eventually_lt_const hε] with n hn
  intro κ δ l L D p P h hδ
  obtain ⟨C,hC,hB,hz⟩ := hlim h hδ
  have hsC : Summable C := summable_decay (by linarith only [hα]) hB
  have hp (j : Fin 3) := plane_zero hsC hz (plane_limit hν h.scale h.size (h.bounded 2) hC j)
  have hlt := (le_abs_self _).trans_lt ((hsq C B hB hp n).trans_lt hn)
  filter_upwards [(blurred_limit hν hC n).eventually_lt_const hlt,h.size.eventually_gt_atTop 0] with i hi hD
  rw [inv_mul_lt_iff₀ (by positivity : 0 < D i^2),mul_comm] at hi
  exact hi.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact
end
