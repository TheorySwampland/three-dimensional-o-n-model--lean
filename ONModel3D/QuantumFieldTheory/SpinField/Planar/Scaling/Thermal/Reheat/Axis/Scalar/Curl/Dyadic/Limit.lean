module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Primary.Sphere.Outside
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Limit.Weak

/-! A uniform bound on the radial images supplies a weak radial limit.
The exterior windows identify its point-word readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Curl.Dyadic

open Critical Critical.Interaction QFTInfra.Foundation QFTInfra.CFT Filter MeasureTheory
open Infrared.Moving (Chart)
open Stress.Multiple.Expansion.Window (Block)
open Stress.Shear.Net (localSpace)
open Stress.Shear.Net.Window (Exterior raw exterior_inner)
open Stress.Shear.Positive (Magnetic outside)
open Stress.Insertion.Radial (size inv_twice vector state vector_eq_state)
open Planar.Recovery.Layer.Match.Sphere (unit)
open FirstZero.Ball (integrate integrate_limit_open)
open Collision.Split (bump bump_at)
open scoped Topology InnerProductSpace

theorem reads_of_limit {μ : FieldLaw 2} {K : Kernel 2} {Δ C : ℝ} {A : ScalarEntries}
    (h : Chart μ K Δ) (P : ℕ → localSpace μ 0 unit.val)
    (hbound : ∀ n, ‖h.contract (P n)‖ ≤ C)
    (hcont : ∀ {n : ℕ} (l : Fin n → Fin 2),
      ContinuousOn (fun y => A n l y 0) (Sphere.exterior n))
    (hread : ∀ (a : Block), Exterior a →
      Tendsto (fun n => ⟪(P n).val, raw h.regular.products a⟫_ℝ) atTop
        (𝓝 (integrate (fun y => (Real.sqrt 2)^a.n * A a.n a.l y 0) a.f))) :
    ∃ v : Magnetic K Δ, Sphere.Reads A v := by
  let U := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨v, hv⟩ := Selection.Return.exists_weak_limit U (fun n => h.contract (P n))
    (Eventually.of_forall hbound)
  have hm (a : Block) (ha : Exterior a) :
      integrate (fun y => ⟪v, outside K Δ a.l y⟫_ℝ) a.f =
        integrate (fun y => (Real.sqrt 2)^a.n * A a.n a.l y 0) a.f := by
    let q := Stress.Shear.Net.Window.radial K Δ (a.invert Δ)
    have he (z : Magnetic K Δ) :
        ⟪z, q⟫_ℝ = integrate (fun y => ⟪z, outside K Δ a.l y⟫_ℝ) a.f := by
      rw [exterior_inner h.conformal z ha]
      exact integral_congr_ae (Eventually.of_forall fun y => mul_comm _ _)
    have hl : Tendsto (fun n => ⟪h.contract (P n), q⟫_ℝ) (U : Filter ℕ) (𝓝 ⟪v, q⟫_ℝ) := by
      simpa only [innerSL_apply_apply, real_inner_comm q] using hv (innerSL ℝ q)
    have hl' := hl.congr fun n => (he _).trans (Sphere.measured h (P n) ha).symm
    exact (he v).symm.trans (tendsto_nhds_unique hl' ((hread a ha).mono_left (Ultrafilter.of_le _)))
  refine ⟨v, fun a => ?_⟩
  have hx : a.outer ∈ Sphere.exterior a.length := ⟨a.outer_distinct, a.outside⟩
  let f := fun j i => bump (a.outer i) j
  have hc : ContinuousOn (fun y => ⟪v, outside K Δ a.label y⟫_ℝ) (Sphere.exterior a.length) :=
    continuousOn_const.inner (Sphere.continuous_outside h _)
  have hL := integrate_limit_open (F := f) (Sphere.open_exterior _) hc hx Rotation.radius_tendsto
    (fun j i => bump_at _ _)
  have hR := integrate_limit_open (F := f) (Sphere.open_exterior _)
    ((continuousOn_const (c := (Real.sqrt 2)^a.length)).mul (hcont a.label))
    hx Rotation.radius_tendsto (fun j i => bump_at _ _)
  have he := tendsto_nhds_unique_of_eventuallyEq hL hR
    ((Sphere.bump_exterior hx a.label).mono fun j hj => hm ⟨a.length, a.label, f j⟩ hj)
  have hinv : inversion ∘ a.outer = a.point := funext fun i => inv_twice (a.point i)
  have hword : outside K Δ a.label a.outer =
      a.scale Δ • vector (Stress.magneticExtension K) Δ a := by
    change size Δ (inversion ∘ a.outer) •
      state (Stress.magneticExtension K) Δ a.label (inversion ∘ a.outer) = _
    rw [hinv, vector_eq_state]
    rfl
  rw [hword, real_inner_smul_right] at he
  exact (eq_div_iff (a.scale_pos Δ).ne').mpr ((mul_comm _ _).trans he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Curl.Dyadic
end
