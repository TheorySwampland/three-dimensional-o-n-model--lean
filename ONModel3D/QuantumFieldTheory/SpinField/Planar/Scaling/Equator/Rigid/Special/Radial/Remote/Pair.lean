module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Remote.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Remote.Group
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Dual.Observer
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A common stress tensor in the complement of two physical boxes.
The same reading at infinity sees the boxes as one grouped input. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Remote

open QFTInfra.Foundation Critical Filter MeasureTheory NonGaussian Metric
open Planar.Stress.Fixed (Observable)
open Planar.Stress.Fixed.Gap.Compact (ProductControl productControl)
open Planar.Stress.Fixed.Construction.WallGate (cost_inner)
open Mobius Mobius.Table
open Selection.Threshold (Fiber)
open Equator.Rigid.Special.Radial.Forecast (Experiment)
open scoped Topology

variable {P : Fiber} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {U : Ultrafilter ℕ} (E : Experiment U P H) (Y : Box U E.mesh.spacing)
    {Λ : Table →ₗ[ℝ] ℝ}

def Pair (Λ : Table →ₗ[ℝ] ℝ) : Prop :=
  Samples E.free E.mesh (E.X * Y.placed) U Λ ∧
  Dual.View E.free E.F E.φ E.system E.tensor E.W E.κ E.M E.δ (2*E.b) Y.size Y.point Λ ∧
  Flux.Decays (tensorAt Λ E.Δ E.W (Fin.elim0 : Fin 0 → Mark) 0)

private theorem separated (h : 10*(2*E.b + Y.size) < ‖Y.point‖) :
    10*((Box.core E).size + Y.size) < dist (Box.core E).point Y.point := by
  change 10*(E.b + Y.size) < dist 0 Y.point
  rw [dist_zero_left]
  linarith only [h,E.positive]

private theorem dual (h : 10*(2*E.b + Y.size) < ‖Y.point‖)
    (hl : Samples E.free E.mesh (E.X * Y.placed) U Λ) :
    Dual E.free E.F E.φ E.Q (2*E.b) Y.size Y.point Λ := by
  obtain ⟨C,hC,hc⟩ := productControl E.free Current.bounded_twist
  let K := C^3 * (E.A * Y.bound)
  refine ⟨fun B _ => ⟨max 1 K,le_max_left ..,?_⟩⟩
  intro v ρ M T hρ hT hx hy _ hp
  have h₁ : 10*((Box.core E).size+ρ) < dist (Box.core E).point v := by
    change 10*(E.b+ρ) < dist 0 v
    rw [dist_zero_left]
    linarith only [hx,E.positive]
  have h₂ : 10*(Y.size+ρ) < dist Y.point v := by rw [dist_comm]; exact hy
  have h₃ : |Λ (place v T)| ≤ K*M := by
    have ht : Tendsto (fun e : ℝ => K*(M+e)) (𝓝[>] 0) (𝓝 (K*M)) := by
      simpa only [add_zero] using ((tendsto_const_nhds (x := M)).add
        (show Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds)).const_mul K
    refine ge_of_tendsto ht ?_
    filter_upwards [self_mem_nhdsWithin] with e he
    let Z := Box.probe E.free E.mesh E.setup.large v hρ hT hp (show 0 < e from he)
    have hb := Box.triple (Box.core E) Y Z hc hC (separated E Y h) h₁ h₂
    rw [Box.core_placed,show Z.placed = E.mesh.read E.free (place v T) from
      Box.probe_placed E.free E.mesh E.setup.large v hρ hT hp he] at hb
    refine (hl.bounded (T := place v T) (B := C^3 * (E.A * Y.bound * (M+e))) hb).2.trans_eq ?_
    unfold K
    ring
  exact h₃.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (hp.nonneg E.cluster hρ.le))

private theorem far (h : 10*(2*E.b + Y.size) < ‖Y.point‖)
    (hr : 0 < Y.size) (hl : Samples E.free E.mesh (E.X * Y.placed) U Λ) :
    Flux.Decays (tensorAt Λ E.Δ E.W (Fin.elim0 : Fin 0 → Mark) 0) := by
  obtain ⟨C,hC,hc⟩ := cost_inner Current.bounded_twist
  let B := 8*E.b + ‖Y.point‖ + 4*Y.size
  have hb := E.positive
  have hB : 0 < B := by unfold B; positivity
  let m := resize E.mesh hB
  have hx : ‖(Box.core E).point‖ + 4*(Box.core E).size < B := by
    change ‖(0 : Point 2)‖ + 4*E.b < B
    rw [norm_zero]
    unfold B
    linarith only [norm_nonneg Y.point,hr,hb]
  have hy : ‖Y.point‖ + 4*Y.size < B := by unfold B; linarith only [hb]
  have hp := Box.pair (Box.core E) Y hc hC (separated E Y h)
    (E.mesh.vanishing.mono_left E.setup.large) (q := m.radius)
    (m.scale.mono_left E.setup.large) ((m.positive hB).filter_mono E.setup.large) hx hy
  rw [Box.core_placed] at hp
  exact decay E hl hB (mul_nonneg (sq_nonneg C) (mul_nonneg (Box.core E).nonneg Y.nonneg)) hp

theorem pair (h : 10*(2*E.b + Y.size) < ‖Y.point‖) (hr : 0 < Y.size) :
    ∃ Λ, Pair E Y Λ := by
  have hb : ∀ᶠ k in U, Planar.Stress.Fixed.IsBoundedObservable ((E.X * Y.placed) k) := by
    filter_upwards [E.setup.priced,Y.bounded] with k hx hy using hx.1.mul hy
  obtain ⟨Λ,hl⟩ := samples E.free E.mesh hb
  exact ⟨Λ,hl,⟨E.raw,E.probe,E.fixed,E.cluster,E.scales,E.dimension,E.setup.size,hr,
    E.stress,E.templates,dual E Y h hl⟩,far E Y h hr hl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction.Remote
end
