module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Context.Price
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Cancellation in the radial space controls a signed reading of a
small table by the sixth power of its scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction

open QFTInfra.Foundation QFTInfra.CFT Critical NonGaussian MeasureTheory Filter Metric
open Equator.Rigid (normalizedKernel)
open Planar.Stress (magneticExtension magneticExtension_spin)
open Planar.Stress.Insertion.Radial (Space Primary Eigen Good Word vector vector_eq_state)
open Planar.Stress.Insertion.Radial.Mirror (evaluate evaluate_smooth active values active_entry)
open Planar.Stress.WardFlux
open Planar.Stress.WardFlux.Single
open Planar.Stress.Visible.Spin (Family)
open Uniqueness.Rank.Radial.Wall.Read (space)
open Thermal.Infrared.Energy (cut)
open Mobius Mobius.Table
open Selection.Letter.Packet.Field.Radial
open scoped Topology ContDiff RealInnerProductSpace

open Planar.Stress.Fixed (Observable)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : LatticeFamily} {p : RealTest} {Q : FieldLaw 2}
    {Δ R₀ : ℝ} {s : System Q Δ} {T : Family (Primary (magneticExtension (normalizedKernel Q)) Δ 3)}
    {W : Fin 3 → Fin 3 → Table} {κ M δ K : ℝ} {m : Mesh ν F p Q R₀} {X : ℕ → Observable} {U : Ultrafilter ℕ}
    {Λ : Table →ₗ[ℝ] ℝ} {hν : IsFreeBoundaryState betaChi ν} {n : ℕ}

/-- Varying tables, superpositions and test functionals with vanishing total radial defect. -/
theorem see_joint (S : Scene hν s T W κ M δ m X U K Λ) {Θ : Type*} [MeasurableSpace Θ]
    (μ : Measure Θ) [IsFiniteMeasure μ] {R B A : ℝ} (hR : 0 < R) (hB : 0 ≤ B) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {d : ℝ}, 0 < d → 2*d < R →
      ∀ {I : Type*} {l : Filter I} [l.NeBot] {f : I → Table →ₗ[ℝ] ℝ} {Y : I → Table}
        {Z : I → Θ → Table} {a b : ℝ},
        (∀ᶠ e in l, Sees hν F p Q R B (f e)) →
        (∀ᶠ e in l, Calm hν F p Q Δ A (Y e)) →
        (∀ᶠ e in l, ∀ᵐ q ∂μ, Calm hν F p Q Δ A (Z e q)) →
        (∀ᶠ e in l, Integrable (fun q => Table.state (normalizedKernel Q) Δ (Z e q)) μ) →
        (∀ᶠ e in l, Integrable (fun q => f e (stretch Δ d (Z e q))) μ) →
        Tendsto (fun e => -Table.state (normalizedKernel Q) Δ (Y e) +
          ∫ q, Table.state (normalizedKernel Q) Δ (Z e q) ∂μ) l (𝓝 0) →
        Tendsto (fun e => f e (stretch Δ d (Y e))) l (𝓝 a) →
        Tendsto (fun e => ∫ q, f e (stretch Δ d (Z e q)) ∂μ) l (𝓝 b) →
        |a - b| ≤ C*d^6 := by
  classical
  obtain ⟨C,hC,hc⟩ := seen_integral hν (b := 6) (by norm_num)
  let D := B*C*((1 + μ.real Set.univ)*A/(R^6))
  refine ⟨D,by unfold D; positivity,?_⟩
  intro d hd hd' I l _ f Y Z a b hf hY hZ hi hj ht ha hb
  let g := Table.state (normalizedKernel Q) Δ
  let u (e : I) := (f e).comp (stretch Δ d).toLinearMap
  have hp := (ht.norm.const_add ((1 + μ.real Set.univ)*A*(d/R)^(6:ℝ))).const_mul (B*C)
  rw [norm_zero,add_zero] at hp
  have h : |-a + b| ≤ B*C*((1 + μ.real Set.univ)*A*(d/R)^(6:ℝ)) := by
    refine le_of_tendsto_of_tendsto (ha.neg.add hb).abs hp ?_
    filter_upwards [hf,hY,hZ,hi,hj] with e hfe hYe hZe hie hje
    have hY' : Tame hν F p Q Δ A (-Y e) := by simpa using (hYe.smul (-1)).toTame
    let z (q : Θ) := if Calm hν F p Q Δ A (Z e q) then Z e q else Y e
    have hz (q : Θ) : Tame hν F p Q Δ A (z q) := by
      unfold z
      split_ifs with h
      · exact h.toTame
      · exact hYe.toTame
    have hu : (fun q => u e (Z e q)) =ᵐ[μ] fun q => u e (z q) := hZe.mono fun q h => by simp [z,h]
    have hg : (fun q => g (Z e q)) =ᵐ[μ] fun q => g (z q) := hZe.mono fun q h => by simp [z,h]
    have h₁ := hc S.raw S.probe S.measured S.cluster S.scales s hfe hd hd' hA hY' hz (hje.congr hu) (hie.congr hg)
    rw [map_neg,map_neg,map_neg] at h₁
    change |-u e (Y e) + ∫ q, u e (Z e q) ∂μ| ≤ B*C*((1 + μ.real Set.univ)*A*(d/R)^(6:ℝ) +
      ‖-g (Y e) + ∫ q, g (Z e q) ∂μ‖)
    rw [integral_congr_ae hu,integral_congr_ae hg]
    exact h₁
  rw [abs_sub_comm,sub_eq_add_neg,add_comm]
  refine h.trans (le_of_eq ?_)
  rw [show (6:ℝ) = ((6 : ℕ) : ℝ) by norm_num,Real.rpow_natCast,div_pow]
  unfold D
  ring

/-- An integral of tables with vanishing total defect in the radial limit. -/
theorem see_cancel (S : Scene hν s T W κ M δ m X U K Λ) {Θ : Type*} [MeasurableSpace Θ]
    (μ : Measure Θ) [IsFiniteMeasure μ] {R B A : ℝ} (hR : 0 < R) (hB : 0 ≤ B) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {f : Table →ₗ[ℝ] ℝ}, Sees hν F p Q R B f → ∀ {d : ℝ}, 0 < d → 2*d < R →
      ∀ {Y : Table} {Z : ℝ → Θ → Table} {a : ℝ}, Calm hν F p Q Δ A Y →
        (∀ᶠ e : ℝ in 𝓝[>] 0, ∀ᵐ q ∂μ, Calm hν F p Q Δ A (Z e q)) →
        (∀ᶠ e : ℝ in 𝓝[>] 0, Integrable (fun q => Table.state (normalizedKernel Q) Δ (Z e q)) μ) →
        (∀ᶠ e : ℝ in 𝓝[>] 0, Integrable (fun q => f (stretch Δ d (Z e q))) μ) →
        Tendsto (fun e => ∫ q, Table.state (normalizedKernel Q) Δ (Z e q) ∂μ) (𝓝[>] 0)
          (𝓝 (Table.state (normalizedKernel Q) Δ Y)) →
        Tendsto (fun e => ∫ q, f (stretch Δ d (Z e q)) ∂μ) (𝓝[>] 0) (𝓝 a) →
        |f (stretch Δ d Y) - a| ≤ C*d^6 := by
  obtain ⟨C,hC,hc⟩ := see_joint S μ hR hB hA
  refine ⟨C,hC,?_⟩
  intro f hf d hd hd' Y Z a hY hZ hi hj ht hl
  refine hc hd hd' (f := fun _ => f) (Y := fun _ => Y) (Z := Z) (.of_forall fun _ => hf)
    (.of_forall fun _ => hY) hZ hi hj ?_ tendsto_const_nhds hl
  simpa only [neg_add_cancel] using ht.const_add (-Table.state (normalizedKernel Q) Δ Y)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction
end
