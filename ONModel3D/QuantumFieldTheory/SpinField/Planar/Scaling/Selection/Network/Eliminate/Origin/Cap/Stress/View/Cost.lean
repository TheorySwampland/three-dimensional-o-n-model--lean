module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Context.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.View.Observe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.View.Strong
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.View.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.View.Focus
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Power
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Price of the residual for a local observer and a reproducing packet. -/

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

variable {R d A B : ℝ} {z : Config 2 n} {x : Point 2} {v : ℝ → Point 2}
    {c : Panel → Fin 3 → Fin 3 → ℝ}

theorem View.energy_bound (S : View hν F p s T W κ M δ R₀ Λ) (μ : Mark) : markEnergy Δ μ ≤ 3 := by
  cases μ with
  | inl l =>
    have h := (Equator.Law.dimension_coarse hν S.raw S.probe
      ⟨S.cluster,S.fixed⟩).2
    rw [Equator.Law.dimension_eq hν S.raw S.probe S.cluster S.scales] at h
    change Δ ≤ 3
    linarith only [h]
  | inr j => exact le_rfl

theorem View.defect_bound (S : View hν F p s T W κ M δ R₀ Λ)
    (h : Clearing R₀ x z R) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {d : ℝ}, 0 < d → 2*d < R → d ≤ 1 → ∀ {v c}, Guided v c B →
      ∀ (η : Fin n → Mark) (μ : Mark) {D : ℝ → Table} {a : ℝ},
      (∀ᶠ r : ℝ in 𝓝[>] 0, Calm hν F p Q Δ A (D r) ∧ Reproduces Q Δ W v c (seed Δ W r μ) (D r)) →
      Tendsto (fun r => view Λ Δ W η z x d r (stretch Δ d (D r))) (𝓝[>] 0) (𝓝 (d^(markEnergy Δ μ)*a)) →
      |a - effect Λ Δ W η z x d v c μ| ≤ C*d^3 := by
  obtain ⟨P,hP,hf⟩ := S.focus_bound h
  obtain ⟨A',r₀,hA',hr₀,hc⟩ := S.packet_calm hB
  obtain ⟨C,hC,hsee⟩ := see_joint_view S (volume.restrict panel) h.pos hP (add_nonneg hA hA')
  refine ⟨C,hC,?_⟩
  intro d hd hd' h₁ v c hv η μ D a hD hlim
  let f (r : ℝ × ℝ) := view Λ Δ W η z x d r.1
  let Y (r : ℝ × ℝ) := D r.1
  let Z (r : ℝ × ℝ) := packet Δ W v c (seed Δ W r.1 μ) r.2
  let g := Table.state (normalizedKernel Q) Δ
  have h₀ : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ r ≤ r₀ ∧ 2*r < R ∧ 2*r < small := by
    filter_upwards [Ioo_mem_nhdsGT hr₀,Ioo_mem_nhdsGT (half_pos h.pos),Ioo_mem_nhdsGT (half_pos small_pos)]
      with r hr h₂ h₃ using ⟨hr.1,hr.2.le,by linarith only [h₂.2],by linarith only [h₃.2]⟩
  have h₀' := nested_fst.eventually h₀
  have hview : ∀ᶠ r in nested, Sees hν F p Q R P (f r) :=
    h₀'.mono fun r hr => hf _ (seat_close _ hd hd') η _ (fun _ => ⟨hr.1,hr.2.2.1⟩)
  have hY : ∀ᶠ r in nested, Calm hν F p Q Δ (A+A') (Y r) :=
    (nested_fst.eventually hD).mono fun _ hr => hr.1.mono (le_add_of_nonneg_right hA')

  have hZ : ∀ᶠ r in nested, ∀ q ∈ panel, Calm hν F p Q Δ (A+A') (Z r q) := by
    filter_upwards [h₀',nested_snd.eventually h₀] with r hr he q hq
    exact (hc v c hv μ _ hr.1 hr.2.1 _ he.1 he.2.1 q hq).mono (le_add_of_nonneg_left hA)
  obtain ⟨_,_,hy⟩ := seed_price S.raw S.probe S.cluster S.templates small_pos
  have hi : ∀ᶠ r in nested, IntegrableOn (fun q => g (Z r q)) panel := by
    filter_upwards [h₀',nested_snd.eventually h₀] with r hr he
    exact (hv.state_continuous S.templates (hy _ hr.1 hr.2.2.2 μ).1 he.1 he.2.2.2).integrableOn_compact panel_compact
  have ht : Tendsto (fun r => -g (Y r) + ∫ q in panel, g (Z r q)) nested (𝓝 0) := by
    refine Tendsto.curry (f := fun r e => -g (Y (r,e)) + ∫ q in panel, g (Z (r,e) q)) ?_
    filter_upwards [h₀,hD] with r hr hr'
    have ht := hr'.2.strong_view S hv (hy _ hr.1 hr.2.2.2 μ).1 hA' (h₀.mono fun e he =>
      hc v c hv μ r hr.1 hr.2.1 e he.1 he.2.1)
    simpa only [neg_add_cancel] using ht.const_add (-Table.state (normalizedKernel Q) Δ (D r))
  obtain ⟨hj,hk⟩ := S.view_limit h hd hd' hv η μ
  have he := hsee hd hd' (f := f) (Y := Y) (Z := Z) hview hY
    (hZ.mono fun _ hr => panel_ae.mono hr) hi hj ht (hlim.comp nested_fst) hk
  have hp := Real.rpow_pos_of_pos hd (markEnergy Δ μ)
  rw [← mul_sub,abs_mul,abs_of_pos hp] at he
  refine (mul_le_mul_iff_right₀ hp).mp (he.trans ?_)
  have hpow : d^3 ≤ d^(markEnergy Δ μ) := by
    rw [← Real.rpow_ofNat]
    exact Real.rpow_le_rpow_of_exponent_ge hd h₁ (S.energy_bound μ)
  rw [show C*d^6 = d^3*(C*d^3) by ring]
  exact mul_le_mul_of_nonneg_right hpow (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction
end
