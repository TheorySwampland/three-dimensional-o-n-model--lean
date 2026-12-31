module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Wall.Residual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Grid.Rate
import Mathlib.Tactic.Linarith

/-! The scalar residual is local in the free cube. Pairing it
with an exterior test gives precisely the marked drift. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport

open Critical NonGaussian Filter MeasureTheory StatisticalMechanics QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction Mesh Response
open Mesh.Root (Nets)
open Response.Annulus (charge)
open Selection.Observation.Estimate.Discrete.Change
open Selection.Observation.Estimate.Discrete.Common
open Equator.Trace.Source.Local.Report
open Equator.Trace.Source.Local.Report.External
open Equator.Trace.Source.Local.Report.External.Shell (Panel Equipped)
open scoped Topology

variable {ν : Grid.Law} {α κ A D β P K : ℝ} {k n : ℕ}

open Rigid.Special.WallFilter.Score (assemble assemble_support assemble_bounded assemble_integral
  sum_price full_local)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Response.Root (Scale)
variable {μ : Grid.Law} {h : ℝ} {r : ℕ} {R : Finset Site} {F : Site → Observable}

variable {z : Spacing → Spacing} {x : Point 2} {s : ℕ}

theorem sensor_inside (hs : Scale n A h) (hu : 128*h ≤ 1) (hr : 16*n ≤ r)
    (hx : ‖x‖ ≤ 3) : Support.patch (mesh n) x (8*h) ⊆ box r := by
  have hn := hs.positive
  have hv : (16:ℝ)*n ≤ r := by exact_mod_cast hr
  have ht : ⌈(‖x‖ + 8*h) / (mesh n).val⌉₊ ≤ r := by
    rw [Nat.ceil_le,mesh_val hn,div_inv_eq_mul]
    nlinarith
  intro y hy
  exact mem_box_norm.mpr ((mem_box_norm.mp (Finset.mem_filter.mp hy).1).trans
    (Nat.cast_le.mpr ht))

theorem residual_local (hs : Scale n A h) (hu : 128*h ≤ 1) (hr : 16*n ≤ r)
    (hx : ‖x‖ ≤ 3) (ht : s + 3*n ≤ r) (hb : ∀ a, IsBoundedObservable (F a))
    (hf : ∀ a, DependsOn (F a) (box s : Set Site)) (i : Fin 3) (d : Fin 2) :
    IsBoundedObservable (residual z n h x i d R F) ∧
      DependsOn (residual z n h x i d R F) (box r : Set Site) := by
  refine ⟨(IsBoundedObservable.of_continuous (continuous_moving ..)).sub
    ((assemble_bounded (bounded_restrict R hb) n).mul
      (IsBoundedObservable.of_continuous (continuous_signal ..))),?_⟩
  intro σ τ e
  have hw := color_agree (s := (Support.patch (mesh n) x (8*h) : Set Site))
    (fun y hy => e y (sensor_inside hs hu hr hx hy)) d
  have hm : (mesh n).val ≤ h := by
    rw [mesh_val hs.positive,inv_le_iff_one_le_mul₀ (Nat.cast_pos.mpr hs.positive)]
    linarith only [hs.length]
  exact congrArg₂ (· - ·) (Support.moving_depends z x hs.spacing hm (0,i) hw)
    (congrArg₂ (· * ·) (assemble_support (local_restrict R hf) ht e)
      (Support.signal_depends z x hs.spacing hm hw))

private theorem integral_restrict (hR : R ⊆ box (3*n)) (hb : ∀ a, IsBoundedObservable (F a))
    {X : Observable} (hx : IsBoundedObservable X) (ν : Grid.Law) :
    (∫ σ, assemble n (restrict R F) σ * X σ ∂ν.toMeasure) =
      (mesh n).val^3 * ∑ a ∈ R, ∫ σ, shift a (F a) σ * X σ ∂ν.toMeasure := by
  rw [assemble_integral (bounded_restrict R hb) hx]
  congr 1
  rw [← Finset.sum_subset hR (f := fun a => ∫ σ, shift a (restrict R F a) σ * X σ ∂ν.toMeasure)
    (fun a _ ha => by simp [restrict,ha,QFTInfra.LatticeMaximalCorrelation.shift])]
  exact Finset.sum_congr rfl fun a ha => by rw [restrict,ite_eq_left ha]

theorem integral_residual (hR : R ⊆ box (3*n)) (hb : ∀ a, IsBoundedObservable (F a))
    {X : Observable} (hx : IsBoundedObservable X) (ν : Grid.Law)
    (x : Point 2) (i : Fin 3) (d : Fin 2) :
    (∫ σ, residual z n h x i d R F σ * X σ ∂ν.toMeasure) =
    drift ν z n h (fun _ : Fin 1 => x) (fun _ => Pi.single i 1) (fun _ => d) X -
      (mesh n).val^3 * ∑ a ∈ R, ∫ σ, shift a (F a) σ *
        (X * product z (mesh n) h (fun _ : Fin 1 => x) (fun _ => d)) σ ∂ν.toMeasure := by
  let V := moving z (mesh n) h x (0,i) d
  let Y := signal z (mesh n) h x d
  let J := assemble n (restrict R F)
  have hv : IsBoundedObservable V := .of_continuous (continuous_moving ..)
  have hy : IsBoundedObservable Y := .of_continuous (continuous_signal ..)
  have hj := assemble_bounded (bounded_restrict R hb) n
  have he (σ) : residual z n h x i d R F σ * X σ = V σ * X σ - J σ * (X * Y) σ := by
    change (V σ - J σ * Y σ) * X σ = V σ * X σ - J σ * (X σ * Y σ)
    rw [sub_mul,mul_assoc,mul_comm (Y σ)]
  simp only [he]
  have hJ : IsBoundedObservable J := hj
  have hI : Integrable (fun σ => J σ * (X * Y) σ) ν.toMeasure := (hJ.mul (hx.mul hy)).integrable ν
  rw [integral_sub ((hv.mul hx).integrable ν) hI]
  unfold J
  rw [integral_restrict (X := X * Y) hR hb (hx.mul hy)]
  simp [drift,External.variation,product,Pi.single_apply,V,Y]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport
end
