module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Sample.Basic
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Magnetic.Joint
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Layer.Choice
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import ONModel3D.QuantumFieldTheory.SpinField.Critical.OppositeAxes
import Mathlib.Tactic.Ring

/-! Along a realizing mesh, each inner word eventually fits in the
lattice wall. The joint exterior and interior word then converges as a
single separated axial moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Sample

open Critical Filter MeasureTheory NonGaussian Stress Stress.Fixed QFTInfra.Foundation
open Stress.Insertion.Radial (Word map_append pairing spin)
open Stress.Fixed.Construction.ContactGrid (spinWord)
open Equator.Rigid (axialUnit axialUnit_kernel normalizedKernel Growth line)
open Letter.Packet.Field.Radial (System)
open scoped Topology

variable {r : ℕ → ℕ}
variable {b : ℕ → Spacing} {R a₁ b₁ : ℝ}

theorem inner_sites (ha : Vanishing b)
    (hr : Tendsto (fun n => (b n).val * (r n : ℝ)) atTop (𝓝 R))
    (hb : b₁ < R) (w : Label a₁ b₁) :
    ∀ᶠ n in atTop, ∀ i, sites (b n) w.val i ∈ box (r n) := by
  have h := Equator.Magnetic.rounded_limit ha
    (Y := fun _ => w.val.point) tendsto_const_nhds
  refine eventually_all.mpr fun i => ?_
  have hi : Tendsto (fun n => ‖position (b n) (sites (b n) w.val i)‖) atTop
      (𝓝 ‖w.val.point i‖) := (tendsto_pi_nhds.mp h i).norm
  have hsmall := ((Collision.norm_le_radius (w.val.point i)).trans_lt (w.property i).2).trans hb
  filter_upwards [hi.eventually_lt hr hsmall] with n hn
  apply mem_box_norm.mpr
  exact (mul_le_mul_iff_right₀ (b n).property).mp
    ((Current.Lattice.Layer.norm_position (b n) _).trans hn.le)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} (hν : IsFreeBoundaryState betaChi ν)

private theorem product_eq (a : Spacing) {n m : ℕ}
    (l : Fin n → Fin 2) (k : Fin m → Fin 2) (x : Fin n → Site) (y : Fin m → Site) :
    (∫ σ, spinWord (axialUnit hν) a l x σ * spinWord (axialUnit hν) a k y σ ∂ν.toMeasure) =
      (axialUnit hν a).val ^ (n+m) * spinMoment ν (Fin.append l k) (Fin.append x y) := by
  rw [spinMoment_append ν l k x y, ← integral_const_mul]
  apply integral_congr_ae
  exact .of_forall fun σ => by
    simp only [spinWord, Finset.prod_mul_distrib, Fin.prod_const, pow_add]
    ring

theorem word_limit {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2} {Δ : ℝ}
    (hS : IsRawField S) (hp : p ≠ 0) (ha : Vanishing b)
    (hl : Tendsto (fun n => law ν S (probeUnit ν S p) (b n)) atTop (𝓝 Q))
    (hr : Tendsto (fun n => (b n).val * (r n : ℝ)) atTop (𝓝 R))
    (hb : b₁ < R) (v : Word) (w : Label a₁ b₁) :
    Tendsto (fun n => ∫ σ, (outerWord hν (b n) Δ v).val σ *
        (innerWord hν (b n) (r n) w.val).val σ ∂ν.toMeasure) atTop
      (𝓝 (pairing (magneticExtension (normalizedKernel Q)) Δ v w.val)) := by
  obtain ⟨_, hg⟩ := Growth.of_twist hν Current.bounded_twist
  have hQ : Q ∈ clusterLaws ν S p := ⟨b,ha,hl⟩
  let Y := Fin.append v.outer w.val.point
  have hy : Function.Injective Y := v.joint_distinct w.val
  have ht := (axialUnit_kernel hν hS hp ha hl (hg.unit hν hS hp hQ)
    (Fin.append v.label w.val.label) hy (Equator.Magnetic.rounded_limit ha
      (Y := fun _ => Y) tendsto_const_nhds)).const_mul ((v.scale Δ)⁻¹)
  have he : pairing (magneticExtension (normalizedKernel Q)) Δ v w.val =
      (v.scale Δ)⁻¹ * normalizedKernel Q _ (Fin.append v.label w.val.label) Y := by
    rw [pairing, spin, magneticExtension_spin]
    rfl
  rw [he]
  refine ht.congr' ?_
  filter_upwards [inner_sites ha hr hb w] with n hn
  change (v.scale Δ)⁻¹ * ((axialUnit hν (b n)).val ^ (v.length+w.val.length) *
      spinMoment ν _ (Collision.cell (b n) ∘ Y)) = _
  rw [show Collision.cell (b n) ∘ Y = Fin.append (outsideSites (b n) v) (sites (b n) w.val) from
      map_append _ _ _]
  calc
    _ = (v.scale Δ)⁻¹ *
        (∫ σ, spinWord (axialUnit hν) (b n) v.label (outsideSites (b n) v) σ *
          spinWord (axialUnit hν) (b n) w.val.label (sites (b n) w.val) σ ∂ν.toMeasure) :=
      congrArg ((v.scale Δ)⁻¹ * ·)
        (product_eq hν (b n) v.label w.val.label (outsideSites (b n) v) (sites (b n) w.val)).symm
    _ = _ := by
      rw [← integral_const_mul, innerWord_apply hν hn]
      apply integral_congr_ae
      exact .of_forall fun σ => by simp only [outerWord, Pi.smul_apply, smul_eq_mul, mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Sample
end
