module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Far.Low
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.View.Shape
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Far.Low
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Far.Limit
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Transfer the two color reflections using just one invariant law.
The spectator is a single grouped input, with no further marks. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Remote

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
open Far

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {Δ R₀ P : ℝ} {s : System Q Δ}
    {T : Family (Primary (magneticExtension (normalizedKernel Q)) Δ 3)}
    {W : Fin 3 → Fin 3 → Table} {κ M δ K : ℝ} {m : Mesh ν F p Q R₀} {X : ℕ → Observable}
    {U : Ultrafilter ℕ} {Λ : Table →ₗ[ℝ] ℝ} {hν : IsFreeBoundaryState betaChi ν} {e : ℝ}

theorem balanced_entry (S : View hν F p s T W κ M δ R₀ Λ)
    {x : Point 2} {z : Config 2 0} (hx : Free₀ R₀ (Fin.cons x z)) (η : Fin 0 → Mark) (i j : Fin 3) :
    Tendsto (fun e => Λ (place x (scaled Δ e (balanced (W i j))) * array Δ W (fun _ => e) η z))
      (𝓝[>] 0) (𝓝 (tensorAt Λ Δ W η z x i j)) := by
  obtain ⟨ho,_,_,_⟩ := Equator.Rigid.Special.Interior.records hν S.raw S.probe S.cluster
  have hc := template_clean S.templates i j
  have hd := clean_mono (inner_mono (show unit ≤ 1 by unfold unit; norm_num)) hc
  have h₁ := even_low s ho 1 (S.stress.neutral i j) hd (S.templates.low i j)
  have h₂ := even_low s ho 0 (S.stress.neutral i j) (even_clean 1 hd) h₁
  have hz := S.zero_response hx η (Submodule.sub_mem _ (balanced_clean hc) hc) (by
    rw [map_sub,map_sub,S.templates.low]
    exact sub_eq_zero.mpr h₂)
  have ht := hz.add (S.entry_limit η hx i j)
  simpa only [scaled,map_sub,smul_sub,sub_mul,sub_add_cancel,zero_add] using ht

private theorem template_value (S : View hν F p s T W κ M δ R₀ Λ)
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

private theorem template_mean (m : Mesh ν F p Q R₀) (S : View hν F p s T W κ M δ R₀ Λ)
    (he : 0 < e) (i j : Fin 3) (y : Point 2) :
    Tendsto (fun k => ∫ σ, m.read hν (place y (scaled Δ e (W i j))) k σ ∂ν.toMeasure)
      atTop (𝓝 0) := by
  have hL : 0 < 2*e+1 := by positivity
  let l := m.shift y (2*e+1) hL.le
  have h := l.limit (hν := hν) S.raw S.probe (scaled_ball S.templates i j he (lt_add_one _))
  rw [template_value S he i j] at h
  refine h.congr fun k => ?_
  rw [read_shift hν m y hL.le]
  have hb : IsBoundedObservable (l.read hν (scaled Δ e (W i j)) k) := sample_bounded _ _ _
  exact (shift_mean hν hb.1 _).symm

theorem centered_entry (S : View hν F p s T W κ M δ R₀ Λ)
    (hC : Carrier hν m X U K Λ) (hU : (U : Filter ℕ) ≤ atTop) (hX : Input m X P)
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
    refine (hC.limit A hA).congr' ?_
    filter_upwards [hb] with k hk
    rw [project,average_mean hν 1 (Report.Projection.average_bounded 0 hk),average_mean hν 0 hk]
    rfl
  have hz := (template_mean m S he i j y).mono_left hU
  have ht := (hC.limit (Z' * A) hc).sub (hmean.mul hz)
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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Remote
end
