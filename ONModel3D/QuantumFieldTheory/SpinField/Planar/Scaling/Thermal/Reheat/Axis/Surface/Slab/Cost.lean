module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Slab.Pin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Coupling
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Color
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Embedding.Local.Bound
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Embedding.Local.Distance

/-! Each sharp-time magnetic leg is approximated on the original thermal coupling. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Slab

open Critical Filter MeasureTheory NonGaussian QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open Collision (grid cell rounded rounded_dist measurable_grid measurable_rounded tendsto_rounded)
open Critical.Drop (axial)
open Length.Return (Active)
open Equator.Rigid.Special.Axis.Margin (pinPoint)
open Equator.Rigid.Special.Axis.Reading (event)
open scoped Topology ContDiff

variable {S : LatticeFamily} {Q : FieldLaw 2} {η c C : ℝ}
    {a z : ℕ → Spacing} {u : ℕ → Length.Band}
open Critical.Rotation (Plane)
open Equator.Rigid.Special.Axis
open Equator.Rigid.Special.Axis.Margin (slabTest slabTest_compact slabTime pinTime)
open Recovery.Plane (space)
open Equator.Loop.Time
open Equator.Plane (place)
open StatisticalMechanics UniqueCFT.Entropy

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} {M : MomentFamily 2}
    {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2} {ψ : Plane → ℝ}

theorem sample_cost (r : Surface.Realization ρ u Q π G (fun j => Recovery.Strong.Mesh.field S (fun _ => z j) (a j)))
    (h : Reheat.Realization S u a z Q) (hS : IsRawField S)
    (hG : Growth η c C) (hη : 0 < η) (hc₀ : 0 < c) (hC : 0 < C) (hm : RepresentsMoments Q M)
    (i : Fin (2 : ℕ+)) (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    {Y : space Q} (hY : Tendsto (fun m => Margin.Color.fieldLeg hm i (slabTest m hψ hc)) atTop (𝓝 Y.val))
    {X : Field 2 → ℝ} (hX : ⇑Y.val =ᵐ[Q.toMeasure] fun w => (X w : ℂ))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ᶠ j in atTop,
      Integrable (fun ξ => (Margin.Color.sample S (fun _ => z j) (a j) i (slabTest n hψ hc) true
        (π j ξ) - X (G ξ)) ^ 2) ρ ∧
      (∫ ξ, (Margin.Color.sample S (fun _ => z j) (a j) i (slabTest n hψ hc) true
        (π j ξ) - X (G ξ)) ^ 2 ∂ρ) ≤ ε := by
  let F (n : ℕ) := slabTest n hψ hc
  let U (n : ℕ) (ξ : Ξ) : ℝ := G ξ (componentTest i (F n))
  let V := Recovery.Plane.Embedding.pull r.field
  have hRead (n : ℕ) : ⇑(V (Margin.Color.fieldLeg hm i (F n))) =ᵐ[ρ] fun ξ => (U n ξ : ℂ) :=
    (Lp.coeFn_compMeasurePreserving _ r.field).trans
      (r.field.quasiMeasurePreserving.ae_eq_comp (Margin.Color.fieldLeg_apply hm i (F n)))
  have hReal : ⇑(V Y.val) =ᵐ[ρ] fun ξ => (X (G ξ) : ℂ) :=
    (Lp.coeFn_compMeasurePreserving _ r.field).trans (r.field.quasiMeasurePreserving.ae_eq_comp hX)
  have hre {u : Lp ℂ 2 ρ} {v : Ξ → ℝ}
      (h : ⇑u =ᵐ[ρ] fun ξ => (v ξ : ℂ)) : MemLp v 2 ρ := by
    refine (Lp.memLp u).re.ae_eq ?_
    filter_upwards [h] with ξ hξ
    change Complex.re (u ξ) = v ξ
    rw [hξ, Complex.ofReal_re]
  have hClose : Tendsto (fun n => ∫ ξ, (U n ξ - X (G ξ)) ^ 2 ∂ρ) atTop (𝓝 0) := by
    have ht := (tendsto_iff_dist_tendsto_zero.mp hY).pow 2
    rw [zero_pow (by decide : (2 : ℕ) ≠ 0)] at ht
    refine ht.congr fun n => ?_
    rw [← V.dist_map]
    exact Recovery.Plane.Embedding.Local.cost (hRead n) hReal
  have hsmall : 0 < ε / 9 := by positivity
  have hpin := pin_cost h hS hG hη hc₀ hC hψ hc hsmall
  filter_upwards [hpin,hClose.eventually_lt_const hsmall] with n hn hclose
  have hmesh := slab_mesh_tendsto r hS h (componentTest i (F n))
  filter_upwards [hn,hmesh.eventually_lt_const hsmall,h.fine.eventually_le_const zero_lt_one]
    with j hj hmesh ha'
  let Z := fun _ : Spacing => z j
  let s (b : Bool) := Margin.Color.sample S Z (a j) i (F n) b
  have hrot := ((Length.input (u j)).symmetric (Margin.Color.frame i).symm).comp (r.mesh j)
  have hs (b : Bool) : MemLp (s b ∘ π j) 2 ρ := by
    have hv := (Trace.sample_memLp (XY.freeState (u j)) hS ha' Z (F n) b).comp_measurePreserving hrot
    refine hv.ae_eq (.of_forall fun ξ => ?_)
    exact Margin.Color.sample_rotate hS Z _ _ _ _ _
  have hpf : (∫ ξ, (s true (π j ξ) - s false (π j ξ)) ^ 2 ∂ρ) < ε / 9 := by
    have hl := (Recovery.Plane.Embedding.Local.sample_gap hrot
      (Trace.measurable_sample hS Z (a j) (F n) true)
      (Trace.measurable_sample hS Z (a j) (F n) false)).trans_lt hj
    simpa only [Function.comp_apply,Margin.Color.sample_rotate hS] using hl
  have hmf : (∫ ξ, (s false (π j ξ) - U n ξ) ^ 2 ∂ρ) < ε / 9 := hmesh
  refine ⟨((hs true).sub (hre hReal)).integrable_sq,?_⟩
  refine (Recovery.Strong.Coupling.chain (hs true) (hs false) (hre (hRead n)) (hre hReal)).trans ?_
  simp only [Function.comp_apply]
  linarith only [hpf,hmf,hclose]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Slab
end
