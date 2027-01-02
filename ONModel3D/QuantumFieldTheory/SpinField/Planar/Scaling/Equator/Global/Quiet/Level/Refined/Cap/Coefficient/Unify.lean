module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Coefficient.Scene
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Coefficient.Choice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Coefficient.ProjectedLimit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Cone.Keep
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Similar.Result

/-! Compare the two charts on the same normalized perturbations. The auxiliary cuts and the dyadic phase may vary between disks, because the original measurement is independent of each cut. -/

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

open UniqueCFT.Geometry.Wedge (conjugate)
variable {p' y t' : ℝ} (m : Cuts G (Level.orbit p₁) (Loop.Ratio.radius p₁) w b p' y)
local notation "Y₁" => forward A.speed V₁ p'
local notation "M₁" => planeNet G.net
local notation "I₁" => m.α*m.i
local notation "O₁" => m.α*m.o
local notation "F₁" => Window.innerForm M₁ G.vacuum κ (Dyadic.step t') 0 p' I₁ O₁

include hν hS hp hQ hn r hP ha g in
theorem unify (ht : t' ∈ Ioo (1:ℝ) 2)
    (ha' : Select.Aligned κ t' (ball 0 p'))
    (a : Test Q c) (α : ℂ) (hα : ‖α‖ ≤ 1/2) :
    Congruence.Scene G (Y₁ (Mark.trial G.vacuum α (vector j a))) 1 κ ∧
      F₁ (Y₁ (Mark.trial G.vacuum α (vector j a))) = F₀ (Mark.trial G.vacuum α (vector j a)) := by
  have hs := r.record.sample.state.scale
  have h₁ := m.target.target.positive
  have hframe := A.frame g (s₀ • w) h₀
  have hY : Y₁ G.vacuum = G.vacuum := (hframe.acts _ (inv_pos.mpr h₁)).inverse.fixed
  have hMap (B : Set ℂ) (ho : IsOpen B) (_ : Bornology.IsBounded B) :
      conjugate Y₁ (placed M₁ s₀ B) = placed M₁ 1 ((fun z => m.α • (z-w)) '' B) := by
    have he := affine (w := w) A.spaceAction A.speed A.dilates hs hP.target.positive m.scale B ho
    rwa [m.size] at he
  have h₀' := (Stabilizer.test hν hS hp hQ hn r a α hα).2.scene
  have hy : Congruence.Scene G (Y₁ (Mark.trial G.vacuum α (vector j a))) 1 κ := by
    rw [Stabilizer.trial_move hY,forward_vector hframe h₁]
    exact trial_scene hν hS hp hQ hn r _ hα
  have h₂ : Select.Aligned κ t' (ball 0 (m.α*b)) := by rw [m.size]; exact ha'
  have he := Stabilizer.Similar.inner h₀' hy m.first m.second m.narrow hY m.scale hMap
    r.record.sample.step ht ha h₂
  rw [placed_one,m.size] at he
  exact ⟨hy,he.symm.trans ((Stabilizer.one h₀' m.first r.record.sample.step ha).trans
    (Stabilizer.one h₀' hP r.record.sample.step ha).symm)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Coefficient
end
