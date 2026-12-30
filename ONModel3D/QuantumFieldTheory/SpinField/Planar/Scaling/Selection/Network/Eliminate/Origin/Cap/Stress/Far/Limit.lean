module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Far.Low
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A fixed positive template width has zero limiting mean. The centered
lattice pairing therefore converges to the mixed reading with the two
color reflections transferred to the insertion. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Far

open QFTInfra.Foundation Critical Filter MeasureTheory NonGaussian
open Equator.Rigid (normalizedKernel)
open Planar.Stress (magneticExtension)
open Planar.Stress.Insertion.Radial (Primary)
open Planar.Stress.Visible.Spin (Family)
open Planar.Stress.Fixed (Observable IsBoundedObservable)
open Planar.Stress.Fixed.Construction.Displacement
open Planar.Stress.Fixed.Construction.Mesh.Grid (centered)
open Planar.Stress.Fixed.Gap (pairing)
open Current.Lattice.Sector (turn_free bounded_turn)
open Selection.Letter.Packet.Field.Radial
open Mobius Mobius.Table
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {Δ R₀ P : ℝ} {s : System Q Δ}
    {T : Family (Primary (magneticExtension (normalizedKernel Q)) Δ 3)}
    {W : Fin 3 → Fin 3 → Table} {κ M δ K : ℝ} {m : Mesh ν F p Q R₀} {X : ℕ → Observable}
    {U : Ultrafilter ℕ} {Λ : Table →ₗ[ℝ] ℝ} {hν : IsFreeBoundaryState betaChi ν} {e : ℝ}

private theorem average_mean (hν : IsFreeBoundaryState betaChi ν)
    (j : Fin 2) {Y : Observable} (hY : IsBoundedObservable Y) :
    (∫ σ, Fold.average j Y σ ∂ν.toMeasure) = ∫ σ, Y σ ∂ν.toMeasure := by
  change (∫ σ, 1/2 * (Y σ + Y (Report.Projection.turn j σ)) ∂ν.toMeasure) = _
  rw [integral_const_mul,integral_add (hY.integrable _) ((bounded_turn hY j).integrable _),
    turn_free hν j Y]
  ring

private theorem value_zero (S : Scene hν s T W κ M δ m X U K Λ)
    (he : 0 < e) (i j : Fin 3) :
    value (normalizedKernel Q) (scaled Δ e (W i j)) = 0 := by
  obtain ⟨B,_,hb⟩ := controlled hν
  have ht : Tendsto (fun L : ℝ => M / L^(3:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_rpow_atTop (by norm_num))
  have ht' := ht.const_mul B
  rw [mul_zero] at ht'
  refine abs_nonpos_iff.mp (ge_of_tendsto ht' ?_)
  filter_upwards [eventually_gt_atTop (2*e)] with L hL
  exact (hb S.raw S.probe S.cluster (by linarith only [he,hL])
    (scaled_ball S.templates i j he hL) (S.templates.price i j e he L hL)).1

private theorem mean_zero (S : Scene hν s T W κ M δ m X U K Λ)
    (he : 0 < e) (i j : Fin 3) (y : Point 2) :
    Tendsto (fun k => ∫ σ, m.read hν (place y (scaled Δ e (W i j))) k σ ∂ν.toMeasure)
      atTop (𝓝 0) := by
  have hL : 0 < 2*e+1 := by positivity
  let l := m.shift y (2*e+1) hL.le
  have h := l.limit (hν := hν) S.raw S.probe (scaled_ball S.templates i j he (lt_add_one _))
  rw [value_zero S he i j] at h
  refine h.congr fun k => ?_
  rw [read_shift hν m y hL.le]
  have hb : IsBoundedObservable (l.read hν (scaled Δ e (W i j)) k) := sample_bounded _ _ _
  exact (shift_mean hν hb.1 _).symm

theorem centered_limit (S : Scene hν s T W κ M δ m X U K Λ)
    (hU : (U : Filter ℕ) ≤ atTop) (hX : Input m X P)
    {A : Table} (hA : A ∈ Clean (beyond R₀)) (he : 0 < e) (i j : Fin 3) (y : Point 2)
    (hc : place y (scaled Δ e (balanced (W i j))) * A ∈ Clean (beyond R₀)) :
    Tendsto (fun k => pairing ν (centered ν (project (X k * m.read hν A k)))
      (m.read hν (place y (scaled Δ e (W i j))) k)) (U : Filter ℕ)
      (𝓝 (Λ (place y (scaled Δ e (balanced (W i j))) * A))) := by
  let Y k := X k * m.read hν A k
  let Z := place y (scaled Δ e (W i j))
  let Z' := place y (scaled Δ e (balanced (W i j)))
  have hb : ∀ᶠ k in (U : Filter ℕ), IsBoundedObservable (Y k) := by
    filter_upwards [hU hX.finite] with k hk
    exact hk.mul (sample_bounded _ _ _)
  have hmean : Tendsto (fun k => ∫ σ, project (Y k) σ ∂ν.toMeasure) (U : Filter ℕ) (𝓝 (Λ A)) := by
    refine (S.carrier.limit A hA).congr' ?_
    filter_upwards [hb] with k hk
    rw [project,average_mean hν 1 (Report.Projection.average_bounded 0 hk),average_mean hν 0 hk]
    rfl
  have hz := (mean_zero S he i j y).mono_left hU
  have ht := (S.carrier.limit (Z' * A) hc).sub (hmean.mul hz)
  rw [mul_zero,sub_zero] at ht
  refine ht.congr' ?_
  filter_upwards [hb] with k hk
  have hk' : IsBoundedObservable (m.read hν Z k) := sample_bounded _ _ _
  have eq : m.read hν Z' k = Fold.average 0 (Fold.average 1 (m.read hν Z k)) :=
    sample_balanced _ _ _ _ _ _
  rw [centered_pairing hν hk hk',← eq]
  refine congrArg (· - _) ?_
  unfold sampled Planar.Stress.Fixed.Gap.pairing
  refine integral_congr_ae (.of_forall fun σ => ?_)
  change X k σ * m.read hν (Z' * A) k σ =
    (X k σ * m.read hν A k σ) * m.read hν Z' k σ
  simp only [Mesh.read,sample_mul,Pi.mul_apply]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Far
end
