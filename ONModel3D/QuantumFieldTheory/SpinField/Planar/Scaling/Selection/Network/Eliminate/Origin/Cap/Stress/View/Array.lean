module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Context.Array
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.View.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.View.Follow
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Continuity of varying mark arrays and convergence under panel integrals. -/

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
    {W : Fin 3 → Fin 3 → Table} {κ M δ : ℝ}
    {Λ : Table →ₗ[ℝ] ℝ} {hν : IsFreeBoundaryState betaChi ν} {n : ℕ}

variable (S : View hν F p s T W κ M δ R₀ Λ)

include S

theorem View.array_continuous (μ : Fin n → Mark) {L : Set (Config 2 n)} (hL : IsCompact L)
    (hx : ∀ x ∈ L, Free₀ R₀ x) :
    ∀ᶠ e in fine n, ContinuousOn (fun x => Λ (array Δ W e μ x)) L := by
  obtain ⟨ρ,hρ,h₀⟩ := apart_compact hL hx
  obtain ⟨_,_,hseed⟩ := seed_price S.raw S.probe S.cluster S.templates hρ
  have hsmall : ∀ᶠ e in fine n, ∀ k, 0 < e k ∧ 2*e k < ρ := by
    refine fine_eventually (P := fun r => 0 < r ∧ 2*r < ρ) ?_
    filter_upwards [Ioo_mem_nhdsGT (half_pos hρ)] with r hr using ⟨hr.1,by linarith only [hr.2]⟩
  filter_upwards [hsmall] with e he
  intro x h
  obtain ⟨hs,hf⟩ := h₀ x h
  let Y (k : Fin n) (z : Config 2 n) := place (z k) (seed Δ W (e k) (μ k))
  have hc := Converges.prod (l := 𝓝 x) Finset.univ (T := Y) (T₀ := fun k => Y k x) (V := fun k => ball (x k) ρ)
    (fun k _ => converges_place (hseed _ (he k).1 (he k).2 _).1 ((continuous_apply k).tendsto x))
    fun i _ j _ hij => ball_disjoint_ball (by linarith only [hs i j hij,hρ])
  have hout : (⋃ k ∈ (Finset.univ : Finset (Fin n)), ball (x k) ρ) ⊆ beyond R₀ := by
    refine Set.iUnion₂_subset fun k _ y hy => ?_
    have h₁ := norm_sub_norm_le (x k) y
    rw [← dist_eq_norm,dist_comm] at h₁
    change 10*R₀ < ‖y‖
    linarith only [h₁,mem_ball.mp hy,hf k,hρ]
  apply ContinuousAt.continuousWithinAt
  exact S.observer.tendsto S.raw S.probe S.fixed S.cluster S.scales s S.dimension hc hout

theorem View.array_integral (μ : Fin n → Mark) {x : Panel → Config 2 n}
    (hx : ContinuousOn x panel) (hf : ∀ q ∈ panel, Free₀ R₀ (x q)) {c : Panel → ℝ} (hc : ContinuousOn c panel) :
    (∀ᶠ e in fine n, IntegrableOn (fun q => c q * Λ (array Δ W e μ (x q))) panel) ∧
    Tendsto (fun e => ∫ q in panel, c q * Λ (array Δ W e μ (x q))) (fine n)
      (𝓝 (∫ q in panel, c q * mean Λ Δ W μ (x q))) := by
  let _ : (fine n).IsCountablyGenerated := by unfold fine; infer_instance
  have hL := panel_compact.image_of_continuousOn hx
  have h₁ : ∀ z ∈ x '' panel, Free₀ R₀ z := by
    rintro _ ⟨q,hq,rfl⟩
    exact hf q hq
  have ha := (S.array_continuous μ hL h₁).mono fun e he =>
    (hc.mul (he.comp hx (Set.mapsTo_image _ _))).integrableOn_compact (μ := volume) panel_compact
  have hm : ContinuousOn (fun q => mean Λ Δ W μ (x q)) panel :=
    fun q hq => (S.continuousAt μ (hf q hq)).comp_continuousWithinAt (hx q hq)
  have hb : IntegrableOn (fun q => ‖c q‖ * (1 + ‖mean Λ Δ W μ (x q)‖)) panel :=
    (hc.norm.mul (continuousOn_const.add hm.norm)).integrableOn_compact panel_compact
  refine ⟨ha,tendsto_integral_filter_of_dominated_convergence _ (ha.mono fun _ he => he.1) ?_ hb
    (panel_ae.mono fun q hq => (S.limit μ (hf q hq)).const_mul _)⟩
  filter_upwards [S.uniform μ hL h₁ one_pos] with e he
  refine panel_ae.mono fun q hq => ?_
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ((norm_le_norm_sub_add _ _).trans (add_le_add ?_ le_rfl)) (norm_nonneg _)
  rw [Real.norm_eq_abs]
  exact he _ ⟨q,hq,rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction
end
