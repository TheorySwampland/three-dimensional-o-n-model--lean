module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Weak
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field.Entry
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report.Public.Bound
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report.Public.Pass
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Tactic.Ring

/-! The averaged report on the lattice, tested by a continuous function of
polynomial growth of finitely many field values, converges to the entry of
the tensor at the cluster law. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field

open Critical NonGaussian MeasureTheory Filter QFTInfra.Foundation Stress
open Collision (State)
open Pair.Physical (localWindow)
open Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Shear.Net (Space)
open Stress.Shear.Net.Law
open Stress.Fixed.Construction.Response (mesh)
open QFTInfra.Lattice.MaximalCorrelation renaming translate → shiftSpin
open scoped Topology InnerProductSpace

variable {ν : State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2} {n : ℕ → ℕ}
    {L : Type} [Fintype L] (col : L → Fin 2) (g : L → RealTest)

variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hn : Tendsto n atTop atTop)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S p) (mesh (n i))) atTop (𝓝 Q))
    (hQ : Q ∈ clusterLaws ν S p)
    (W : Grid.Window) (H : Grid.Marks) (k : ℕ) (hk : 1 ≤ (k:ℝ)) (hg : 4 ≤ (k:ℝ))
    {M : ℝ} (hM : 1 ≤ M)

include hν hS hp hn hl hQ hg hM in
theorem weak_entry (ε : Spacing) {v : ℕ → Site} {x : Point 2}
    (hv : Tendsto (fun u => position (mesh (n u)) (v u)) atTop (𝓝 x))
    (hgc : ∀ l, HasCompactSupport ⇑(g l)) {h : (L → ℝ) → ℝ} (hh : Moderate h) (i j : Fin 3) :
    Tendsto (fun u => (n u:ℝ)^3 * ∫ σ, Grid.Net.reading W ν H k ((n u:ℝ)*ε.val) M (shiftSpin (v u) σ) i j *
        h (values col g ((probeUnit ν S p (mesh (n u))).val • S (mesh (n u)) σ)) ∂ν.toMeasure) atTop
      (𝓝 (∫ ω, entry Q W H k hk M ε x i j ω * h (values col g ω) ∂Q.toMeasure)) := by
  let z := probeUnit ν S p
  let e := fun u => mesh (n u)
  let ℓ := fun u => (n u:ℝ)*ε.val
  let D := Sensor.table (localWindow W Q ε.val) H k hk M 3 ε x
  let f u σ := h (values col g ((z (e u)).val • S (e u) σ))
  let F u t := Report.Public.entry W ν H k (ℓ u) M i j t (v u)
  have he : Vanishing e := Response.mesh_vanishing.comp hn
  have hℓ : ∀ᶠ u in atTop, 4 ≤ ℓ u :=
    ((tendsto_natCast_atTop_atTop.comp hn).atTop_mul_const ε.property).eventually_ge_atTop 4
  have ha : ∀ᶠ u in atTop, (e u).val * ℓ u = ε.val := by
    filter_upwards [hn.eventually (eventually_gt_atTop 0)] with u hu
    rw [show (e u).val = _ from Response.mesh_val hu,inv_mul_cancel_left₀ (by positivity)]
  have hc := (Pair.Physical.conversion hν hS hp hn hl ε.property).2
  have hlim := Selection.probe_limit_of_tendsto hν hS hp he hl
  have hr := FirstZero.cluster_regular hν hS hp hQ
  obtain ⟨_,hx⟩ := (design hν hS hp hn hl hQ W H k hk hM ε x).affine_plan (Grid.entry i j)
  obtain ⟨C,hC,hB⟩ := moderate_lp col g hν hS hlim hgc hh
  let Z : Space Q := hC.toLp
  have hZ : Z =ᵐ[Q.toMeasure] fun ω => h (values col g ω) := MemLp.coeFn_toLp _
  have hhm (u) : Measurable (f u) :=
    (hh.1.measurable.comp (measurable_values col g)).comp (lattice_scaled hS z (e u)).1
  have hF : ∀ᶠ u in atTop, ∀ t, MemLp (F u t) 2 ν.toMeasure ∧ lpNorm (F u t) 2 ν.toMeasure ≤ _ :=
    hℓ.mono fun u hu t => Report.Public.entry_bound hν W H hg hu hM i j t (v u)
  have hG : ∀ᶠ u in atTop, ∀ _ : Grid.Net.Public H, MemLp (f u) 2 ν.toMeasure ∧
      lpNorm (f u) 2 ν.toMeasure ≤ C := hB.mono fun _ h _ => h
  have hpass := Report.Public.pass (F := F) (G := fun u _ => f u) (Grid.Net.law H).toMeasure
    (fun u => Report.Public.measurable_entry W ν H k (ℓ u) M i j (v u))
    (fun u => (hhm u).comp measurable_snd) hF hG
    (K := fun t _ => ⟪Stress.Shear.Net.Law.reading Q (D t) M (affine D (Grid.entry i j) t),Z⟫_ℝ)
    (fun t _ => by
      have h₁ := weak_table W H k hk col g hν hS hlim he hℓ ha hc hg hM hv t
        (affine D (Grid.entry i j) t) hgc hh
      refine h₁.mono_right (congrArg 𝓝 ?_).le
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hx.reading_ae hr t,hZ] with ω h₃ h₄
      rw [Real.inner_apply,h₃,h₄]
      rfl)
  have hin := hx.inner_plan hr (Grid.Net.law H).toMeasure (Sensor.intensity k ε) (Z)
  have hout : (∫ ω, entry Q W H k hk M ε x i j ω * h (values col g ω) ∂Q.toMeasure) =
      ⟪entry Q W H k hk M ε x i j,Z⟫_ℝ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hZ] with ω h₄
    rw [Real.inner_apply,h₄]
  rw [hout,show ⟪entry Q W H k hk M ε x i j,Z⟫_ℝ = _ from hin]
  simp only [integral_const,probReal_univ,one_smul] at hpass
  refine (hpass.const_mul (Sensor.intensity k ε)).congr' ?_
  filter_upwards [hℓ,ha,hn.eventually (eventually_gt_atTop 0)] with u h₁ h₂ h₃
  have h₅ : (∫ σ, Grid.Net.reading W ν H k (ℓ u) M (shiftSpin (v u) σ) i j * f u σ ∂ν.toMeasure) =
      ((k:ℝ)^3 * (ℓ u)⁻¹^3) * ∫ σ, (∫ t, F u t σ ∂(Grid.Net.law H).toMeasure) * f u σ ∂ν.toMeasure := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun σ => ?_)
    exact (congrArg (· * f u σ) (Report.Public.entry_eq hν W H hg h₁ hM i j (v u) σ)).trans (mul_assoc ..)
  refine Eq.trans ?_ (congrArg ((n u:ℝ)^3 * ·) h₅.symm)
  rw [← mul_assoc]
  refine congrArg (· * _) ?_
  rw [Sensor.intensity,← h₂,show (e u).val = _ from Response.mesh_val h₃]
  rw [mul_inv,inv_inv]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Field
end
