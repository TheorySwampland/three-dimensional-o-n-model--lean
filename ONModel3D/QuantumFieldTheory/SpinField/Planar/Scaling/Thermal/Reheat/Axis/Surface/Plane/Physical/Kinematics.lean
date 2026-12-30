module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Frame.Half.Commute
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Frame.Supply.Exchange
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Physical.Open
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Physical.Symmetry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Shear.Strict
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Turn.Frame

/-! The geometric action on fixed operators passes first to the full
open net, then to the spacetime representation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Physical.Frame

open Equator.Loop.Time
open Light.Plane (rectangle)
open UniqueCFT.Entropy
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra (Cyclic)
open UniqueCFT.Geometry.Wedge (Translation ofSpaceTime)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.GNS.Spectrum.Completion (Generated)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open Equator.Rigid.Special.Axis.MagneticNet
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open Set

variable {Ω : H} {N : Set ℂ → VonNeumannAlgebra H} {T : Translation H}
    {C : ℂ → H →L[ℂ] H} (P : Frame Ω N T C) (hA : Light.Symmetry.Ambient Ω N)

open Light.Symmetry (stabilizer mem_stabilizer Magnetic Frames)
open UniqueCFT.Geometry.Wedge
open UniqueCFT.Modular.Table (translation)
open Filter
open scoped Topology

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {J : F →ₗᵢ[ℂ] H}

open Equator.Rigid.Special.Axis
open Equator.Projection.Gevrey (windows)
open UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open QFTInfra.Foundation.Minkowski QFTInfra.WightmanAxiom
open Shear (Implements)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {A : JointField 2 E (Fin 2)} {W : JointDistribution 2 (Fin 2)}
    {S : Equator.Projection.Entire.System A (windows (5/4))} {hl : A.IsLocal}
    {hw : A.Represents W} {hW : IsWightmanMultiplet W}
    {I : E →ₗᵢ[ℂ] H}

/-- The magnetic compression on a half-plane coincides with the one
from the initial-record isometry, since their ranges agree. -/
theorem exchange [CompleteSpace F]
    (K : Kinematics (MagneticNet.ground S hl hw hW))
    (hL : LocalEmbedding (MagneticNet.ground S hl hw hW) P.model I)
    (heq : Set.range I = Set.range J)
    (X Y : Set ℂ) (hX : IsOpen X) (hY : IsOpen Y)
    (hb : Bornology.IsBounded X) (hsep : ∀ y ∈ Y,
      ∃ a b, X ⊆ Lower.Frame.side a b ∧ y ∈ Lower.Frame.far a b) :
    ∀ A ∈ N X, ∀ B ∈ N Y,
      let q := J.toContinuousLinearMap.comp J.toContinuousLinearMap.adjoint
      q * A * q * B * q = q * B * q * A * q := by
  intro A₀ hA₀ B₀ hB₀
  have hcomm := Lower.Frame.compress_commute hL K P.generated P.compatible
    P.cyclic hX hb hY hsep hA₀ hB₀
  have h := Lower.Frame.corner_exchange hcomm
  rw [Lower.Frame.projection_eq I J heq] at h
  exact h

include hA in
theorem physical_modular (hs : Null.Spectrum T) {D : VonNeumannAlgebra H}
    (m : Magnetic Ω N J D) (f : Frames Ω N J D)
    (hspace : ∀ y x, x ∈ Set.range J → T.op (UniqueCFT.Geometry.Pulse.plane y) x ∈ Set.range J)
    (K : Kinematics (MagneticNet.ground S hl hw hW))
    (hL : LocalEmbedding (MagneticNet.ground S hl hw hW) P.model I)
    (heq : Set.range I = Set.range J)
    (hNorm : ∀ t x, I ((Transfer.translation S.regular S.adjoint hw hW).op (t,0,t) x) =
      T.op (t,0,t) (I x)) :
    (∀ s > 0, ∀ O, IsOpen O →
      conjugate (boostAt P.model.vacuum (P.model.net.cut 0) s) (P.model.net.alg O) =
        P.model.net.alg (boost s '' O)) ∧
    ∀ O, IsOpen O → (mirror P.model.base).image (P.model.net.alg O) = P.model.net.alg (reflect ⁻¹' O) := by
  let U₀ := stabilizer N J
  have hΩ (u : U₀) : u.val Ω = Ω := m.fixed u.property
  have hm (u : U₀) (B : Set ℂ) (ho : IsOpen B) : conjugate u.val (N B) = N B :=
    (mem_stabilizer.mp u.property).2 B ho
  have hf (x : H) : (∀ u : U₀, u.val x = x) ↔ x ∈ Set.range I := by
    rw [heq]
    exact m.fixed_iff hA f x
  have hfield (u : U₀) (O : Set Point) (ho : IsOpen O) :
      conjugate u.val (P.model.net.alg O) ≤ P.model.net.alg O :=
    ((P.stabilizes hA hs m hspace u).2 O ho).le
  refine P.physical_open hA hs
    (m.commutes hA) (m.orbit hA) hΩ (fun u B ho => (hm u B ho).le) ?_ ?_
  · intro s hpos p L hL' Y
    exact fixed_transport hL K P.covariant P.vacuum hs hNorm
      (fun u : U₀ => u.val) hf hfield hpos p L hL' Y
  · intro p L hL' Y hY hy
    exact Mirror.fixed_forward hL K P.covariant P.vacuum hs hNorm
      (fun u : U₀ => u.val) hf hfield p L hL' hY hy

theorem kinematics (hs : Null.Spectrum T) {X : Motion H}
    (hex : Implements P.model T Swap.exchange X) (hsq : X * X = 1)
    (h : (∀ s > 0, ∀ O, IsOpen O →
      conjugate (boostAt P.model.vacuum (P.model.net.cut 0) s) (P.model.net.alg O) =
        P.model.net.alg (boost s '' O)) ∧
    ∀ O, IsOpen O → (mirror P.model.base).image (P.model.net.alg O) = P.model.net.alg (reflect ⁻¹' O)) :
    Nonempty (Kinematics P.model) := by
  let G := P.model
  let B := boostAt G.vacuum (G.net.cut 0)
  have hv : ∀ p, T.op p G.vacuum = G.vacuum := P.vacuum
  have hb := (Null.translate P.covariant hv hs).1
  have hi (r : ℝ) (hr : 0 < r) : Implements G T (boost r) (B r) := by
    refine ⟨?_,hb r hr,h.1 r hr,fun _ => Turn.isOpen_boost_image hr⟩
    dsimp only [B]
    rw [boostAt_eq G.base,unitary_vacuum]
  obtain ⟨Q,hQ,hadd,hscale⟩ := Shear.strict hex hsq hi
  exact Shear.kinematics T G P.covariant hv hb Q hadd (fun b => (hQ b).vacuum)
    (fun b => (hQ b).translate) (fun b => (hQ b).image) hscale h.1 h.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Physical.Frame
end
