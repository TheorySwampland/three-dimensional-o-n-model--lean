module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Torque.Move
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Flux.Pole.Vary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Stress.Dual.Flux
import Mathlib.Tactic.Linarith

/-! The two-box stress limit is independent of the rounding scheme
throughout the annulus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Torque

open QFTInfra.Foundation Filter MeasureTheory Critical NonGaussian
open Stress.Fixed
open Stress (Tensor)
open Axis.Purity.Insert (Grid Column)
open Selection.Network.Mobius (Table)
open Selection.Network.Mobius.Table (place)
open Selection.Network.Eliminate.Origin.Cap.Traction
open Selection.Network.Eliminate.Origin.Cap.Traction.Remote (Box)
open Source.Flux.Pole (region value)
open Radial.Vertical (tensor)
open QFTInfra.LatticeMaximalCorrelation (shift)
open scoped Topology ContDiff

variable {u : Ultrafilter ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {hν : IsFreeBoundaryState betaChi ν} {t : ℕ → ℝ} {g : Grid hν u t}
    {D : ℝ} {X Y Z : ℕ → Observable} {W : Box u g.a}
    {Λ : Selection.Network.Mobius.Table →ₗ[ℝ] ℝ} {K : Column g} {T U S : Point 2 → Tensor}

def Far {a : ℕ → Spacing} (D : ℝ) (W : Box u a) : Prop :=
  10*W.size + 8*D < ‖W.point‖

theorem Far.separate {a : ℕ → Spacing} {W : Box u a} (hf : Far D W) {b : ℝ} (hb : 0 < b) (hd : 32*b < D) :
    10*(2*b + W.size) < ‖W.point‖ := by
  unfold Far at hf
  linarith only [hf,hb,hd]

theorem Far.free {a : ℕ → Spacing} {W : Box u a} (hf : Far D W) {b : ℝ} (hb : 0 < b) (hd : 32*b < D)
    {x : Point 2} (hx : x ∈ band D) : Dual.Free (2*b) W.size W.point x := by
  have hu := norm_le_norm_sub_add W.point x
  rw [← dist_eq_norm,dist_comm] at hu
  unfold Far at hf
  exact ⟨by linarith only [hx.1,hb,hd],by linarith only [hf,hb,hd,hx.2,hu]⟩

def read (K : Column g) (X Y : ℕ → Observable) (π : ℕ → Point 2 → Site)
    (x : Point 2) (j k : Fin 3) (p : ℝ × ℕ) : ℝ :=
  Source.Flux.Pole.value g (X * Y) π (place x (Selection.Network.Eliminate.Origin.Cap.Traction.scaled K.Δ p.1 (K.table j k))) p.2

structure Tracks (K : Column g) (X Y : ℕ → Observable) (T : Point 2 → Tensor) (D : ℝ) : Prop where
  balanced : Balanced T D
  bounded : ∀ᶠ n in u, IsBoundedObservable (X n)
  reads : ∀ x ∈ band D, ∀ {π}, g.Follows π → ∀ j k,
    Tendsto (read K X Y π x j k) ((𝓝[>] 0).curry (u : Filter ℕ)) (𝓝 (T x j k))

theorem tracks (K : Column g) (A W : Box u g.a) (ha : A.point = 0)
    (hb : 0 < A.size) (hd : 32*A.size < D) (hf : Far D W)
    {B : ℝ} {hB : 0 ≤ B}
    (hΛ : Remote.Samples hν (g.mesh g.follows_cell hB) (A.placed * W.placed) u Λ)
    (hS : Dual.View hν g.F g.p K.system K.tensor K.table K.step K.M K.δ
      (2*A.size) W.size W.point Λ) : Tracks K A.placed W.placed (Radial.Vertical.tensor K Λ) D := by
  refine ⟨?_,A.bounded,?_⟩
  · intro V hv hk
    exact ⟨fun x hx => hS.tensor_continuousAt (hf.free hb hd hx),
      fun hχ hc hs => hS.charge_zero hv hk hχ hc fun x hx => hf.free hb hd (hs x hx)⟩
  intro x hx π hπ j k
  have he := hf.free hb hd hx
  have hu := Source.Flux.Pole.surround g ha (hf.separate hb hd) he hb
  refine Source.Flux.Pole.vary K ?_ hΛ hu hπ j k (hS.entry_limit he j k)
  filter_upwards [A.bounded,W.bounded] with n h₁ h₂ using h₁.mul h₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Torque
end
