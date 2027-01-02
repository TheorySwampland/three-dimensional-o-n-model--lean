module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Frame.Companion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Evolution.Path
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Observer.Normal

/-! The same physical disk measurement supplies both vertical germs.
A pair of real orthogonal reflections can therefore be applied
after any sufficiently small imaginary time shift. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Evolution

open Critical Filter Set Metric
open UniqueCFT.Modular
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Geometry.Wedge (Motion Translation conjugate)
open Rigid.Special.Axis.Dilation (Speed)
open Thermal.Dose.Transport.Physical (scaling)
open Real (log)
open scoped Topology InnerProductSpace
attribute [local instance] InnerProductSpace.complexToReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {T : Translation H} {R : Spacing} {r t : ℝ}
    {x y : H}
local notation "B" => planeNet G.net (ball 0 1)
open Planar.Recovery.Plane (space)
open Selection.Letter.Packet.Field
variable {Q : FieldLaw 2} {Δ c : ℝ} {s : Radial.System Q Δ} {d : Scalar.Law Q c Δ}
    {j : space Q →ₗᵢ[ℂ] H} (P : Mode.Embedding s d j)
local notation "E" => Uniqueness.Rank.Radial.Wall.Read.space Q Δ
local notation "K₁" => Stress.magneticExtension (Rigid.normalizedKernel Q)
local notation "C₀" => Mode.core s c
variable (u : Cyclic (planeNet G.net (ball 0 1)) G.vacuum)
    (v : Cyclic (planeNet G.net (ball 0 1)).commutant G.vacuum)
    (b : Speed G T)
local notation "U₀" => unitary (standard u v)
open Rigid.Special.Axis.Dilation (Space)
open Thermal.Dose.Transport.Physical (inversion radial heats)
open Thermal.Dose.Transport.Physical.Quarter (Reading)
open UniqueCFT.Entropy.Pressure (heat)
open Scalar (Test)
open Cayley (Far)
variable {V : ℝ → Motion H} (f : Space G T V)
    {W : Motion H} {k : Keeps Q Level.Even.Sign.antipode}
    (g : Scalar.Placement G j W d k)
local notation "A₀" => radial (inversion b) (scaling b) (heat f.clock)
open Pose (near)
variable {A : Test Q c → ℂ} {w : ℂ} {D : ℝ} {hD : 0 < D}
    {h : Supports u v b R r} {i : Fin 3} {a : ℝ} {y z : Source Q c}

omit [CompleteSpace H] in
theorem test_value (hx : Observer.Normal P A w hD x)
    (a : Test Q c) (he : near d w hD a = y.val) : ⟪x,observe P y⟫_ℂ = A a := by
  have hh : Far (near d w hD a) := he.symm ▸ y.property
  rw [observe,hx.observe a hh,Mode.identify s false hh y.property he]

omit [CompleteSpace H] in
theorem spatial_value (hx : Observer.Normal P A w (mul_pos hD R.property) x)
    (hA : Frame.Fixed d A w D) (hi : i ≠ 0) (ha : Frame.Short a)
    (hm : Frame.Maps Δ y.val z.val (Frame.normalized i 1 R.val a)) :
    ⟪x,observe P z⟫_ℂ = ⟪x,observe P y⟫_ℂ := by
  obtain ⟨y',hy⟩ := Port.onto d w (mul_pos hD R.property) y.val
  obtain ⟨z',hz⟩ := Port.onto d w (mul_pos hD R.property) z.val
  rw [test_value (hD := mul_pos hD R.property) P hx z' hz,test_value (hD := mul_pos hD R.property) P hx y' hy]
  exact Frame.fixed hA hD hi ha R (by rw [hy,hz]; exact hm)

omit [CompleteSpace H] in
theorem germs (hx : Observer.Normal P A w (mul_pos hD R.property) x)
    (hA : Frame.Fixed d A w D) (hi : i ≠ 0) (ha : Frame.Short a)
    (hm : Frame.Maps Δ y.val z.val (Frame.normalized i 1 R.val a)) :
    ∀ᶠ θ in 𝓝 (0:ℝ), ⟪x,observe P (Frame.path d R z θ)⟫_ℂ =
      ⟪x,observe P (Frame.path d R y θ)⟫_ℂ :=
  (Frame.companion (d := d) hi ha hm).mono fun _ hh => spatial_value (hD := hD) (R := R) P hx hA hi ha hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Evolution
end
