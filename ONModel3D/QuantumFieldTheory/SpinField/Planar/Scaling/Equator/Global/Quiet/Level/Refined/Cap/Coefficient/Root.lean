module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Coefficient.Unify
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Coefficient.Roots
import Mathlib.Tactic.Linarith

/-! Read a principal entry at any fixed positive test radius. Its full row need not converge, since the inverse radial lift of the translated primary is magnetic. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Coefficient

open Critical Critical.Interaction Filter Set Metric MeasureTheory
open NonGaussian (betaChi)
open Planar.Recovery.Plane (space)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open Scalar (Test generated generators)
open Fast (vector)
open Loop.Ratio (radius)
open Refined.Dyadic (step)
open Cap.Window (innerForm outerForm)
open scoped Topology InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {x : H} {ν : Collision.State} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {j : space Q →ₗᵢ[ℂ] H} {c Δ t T b δ i o δ' i₀ o₀ : ℝ}
    {p₁ : ℝ × ℝ} {w : ℂ} {e : Scalar.Law Q c Δ}
    {hΔ : Δ ∈ Ioo (0:ℝ) 1} {hT : 1 ≤ T}
local notation "M₀" => Table.net G p₁
local notation "s₀" => Level.orbit p₁
local notation "κ" => Loop.Ratio.radius p₁
local notation "F₀" => Window.innerForm (Table.net G p₁) G.vacuum (Loop.Ratio.radius p₁)
    (Dyadic.step t) w b i₀ o₀
local notation "W₀" => Echo.amplitude j G.vacuum
    (Window.innerForm (Table.net G p₁) G.vacuum (Loop.Ratio.radius p₁)
    (Dyadic.step t) w b i₀ o₀)
variable [TopologicalSpace.SeparableSpace H]
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (r : Echo.Sample G j e hΔ hT x p₁ t)
    (hP : Pair (Table.net G p₁) (radius p₁) w b δ i₀ o₀)
    (ha : Select.Aligned (radius p₁) t (ball w b))

open UniqueCFT.Modular (Cyclic standard unitary)
open UniqueCFT.Geometry.Wedge (Motion)
open UniqueCFT.Entropy.Pressure (heat)
open Thermal.Dose.Transport.Physical (inversion scaling radial unitRadial)
open Selection.Letter.Packet.Field
open Scalar (Placement)
open Real (exp log)
attribute [local instance] InnerProductSpace.complexToReal
variable {k : Keeps Q Level.Even.Sign.antipode} {U : Motion H} {s : Radial.System Q Δ}
    (A : Cone.Physics G j e)
    (u : Cyclic (planeNet G.net (ball 0 1)) G.vacuum)
    (v : Cyclic (planeNet G.net (ball 0 1)).commutant G.vacuum)
    (P : Mode.Embedding s e j) (g : Placement G j U e k)
    (hg : Cross.Full g.half) (hk : Pose.UnitPolar G j c) (h : Plane.Vertex.Joint Q)
    {X : ℝ → H}
    (jX : Observer.Family P (Echo.amplitude j G.vacuum
      (Window.innerForm (Table.net G p₁) G.vacuum (Loop.Ratio.radius p₁)
        (Dyadic.step t) w b i₀ o₀)) (Level.orbit p₁ • w)
      (mul_pos r.record.sample.state.scale hP.target.positive) X)
    (charts : ∀ s > 0, Reservoir.Charts (placed (planeNet G.net) s) G.vacuum U
      (generated (generators j c)) (2*Δ))
local notation "D₁" => planeNet G.net (ball 0 1)
local notation "K₁" => generated (generators j c)
local notation "J₁" => inversion A.speed
local notation "L₁" => scaling A.speed
local notation "B₁" => heat A.spaceAction.clock
local notation "E₁" => standard u v
local notation "E₂" => standard (And.left A.reading.disk) (And.right A.reading.disk)
local notation "A₁" => radial (inversion A.speed) (scaling A.speed) (heat A.spaceAction.clock)
local notation "U₁" => unitRadial (inversion A.speed) (scaling A.speed) (heat A.spaceAction.clock)
local notation "T₁" => Observer.trajectory J₁ L₁ B₁ E₁ X
local notation "T₂" => Observer.trajectory J₁ L₁ B₁ E₂ X
local notation "V₁" => Coefficient.chart A.speed (s₀ • w) (s₀*b)
local notation "D₀" => s₀*b
local notation "h₀" => mul_pos r.record.sample.state.scale hP.target.positive
open Stress.Insertion.Radial (Primary primary_mem)
open Thermal.Dose.Transport.Physical (unit_mem)
open Twist.Assembly (Principal)
open Twist.Price (Actual)
variable {y C L t' R σ ε d : ℝ} {m n N : ℕ}
    {z : Primary (Stress.magneticExtension (Rigid.normalizedKernel Q)) Δ d}
local notation "Z₀" => P.map z.val
local notation "M₁" => planeNet G.net
local notation "Y₀" => Twist.Fan.radius y R
local notation "Q₀" => Twist.Assembly.radius y
local notation "U₀" => unitary (standard u v)
local notation "G₀" => Stress.magneticExtension (Rigid.normalizedKernel Q)
local notation "W₁" => common A.speed σ y C
local notation "D₂" => Twist.Sheet.normalize A.speed A.rotations σ y n
variable [(generated (generators j c)).HasOrthogonalProjection]
    {F : ℕ → H → ℝ} {Y : ℕ → H} {z₀ : H}

include hν hS hp hQ hn r hP ha P g hg hk h jX in
theorem root (hs : |σ| = 1) (hy : y ∈ Ioc (0:ℝ) 1)
    (hR : R ∈ Ioc (0:ℝ) 2) (hC : 512 ≤ C)
    (q : Cuts G s₀ κ w b Y₀ y)
    {a : Cyclic (planeNet G.net (ball 0 (Twist.Fan.radius y R/q.r))) G.vacuum}
    {a' : Cyclic (planeNet G.net (ball 0 (Twist.Fan.radius y R/q.r))).commutant G.vacuum}
    (ht : t' ∈ Ioo (1:ℝ) 2)
    (hf : Principal M₁ G.vacuum K₁ κ t' Y₀ (q.α*q.i) (q.α*q.o) a a' F Y z₀)
    (hz : z.val ∈ Mode.core s c)
    (hx : U₀ (-(elapsed σ y R)) Z₀ ∈ range (A₁ q.r))
    (hε : 0 < ε) :
    ∀ᶠ l in atTop, ∃ x, Actual u v (F l ∘ (W₁).symm) x ∧
      ‖⟪C^d • Z₀,x⟫_ℂ - R^d • T₁ Z₀ (elapsed σ y R)‖ ≤ ε := by
  have m := r.record.sample.state
  have hv := A.frame g (s₀ • w) h₀
  have hp' := q.target.target.positive
  have hb := A.disk_scale q.positive
  have he := principal_vector P g hg hk (Arc.one hν hS hp hQ hn e hΔ)
    (Cone.Physics.sector g) u v hv hp' q.radius hb jX hf ht
    (unify hν hS hp hQ hn r hP ha A g q ht hf.aligned)
  obtain ⟨Y',hY,hY'⟩ := projected_limit u v hv hp' q.radius.1 hb hf he
  have hr : q.r ∈ Ioc (0:ℝ) 1 := ⟨q.radius.1,q.radius.2.le⟩
  have hi : Y₀/q.r ≤ 1-y/16 := by linarith only [q.room,hy.1]
  have hξ := A.lift u v P g hg h hr (P.mem hz) hx
  rw [Observer.trajectory,Observer.value_eq A.stage.heats (A.compatible P g hg h jX) q.radius hx]
  exact principal_limit P h hν hS hp hQ g hg hk u v A.spaceAction A.speed A.kinematics
    A.unit A.clock hs hy hR hC hr hi m.circles m.net hz hx hξ hY hY' hε

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Coefficient
end
