module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Width.Intrinsic.Time
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Surface.Net

/-! The plane net and the real time group generate every spacetime algebra. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Width.Intrinsic

open Rigid.Special.Axis.MagneticNet.Null (Spectrum)
open Loop.Time.Lower.Surface (sectionAt section_open stage slice)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Modular.Table (translation)
open UniqueCFT.Geometry.Wedge (Point Translation)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.Planar (represent represent_le represent_conjugate moveUnitary)

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {G : Ground H} {G' : Ground K} {T : Translation H} {T' : Translation K} {U : H ≃ₗᵢ[ℂ] K}

structure Dynamics (G : Ground H) (T : Translation H) : Prop where
  covariant : T.Covariant G.net.alg
  fixed : ∀ p, T.op p G.vacuum = G.vacuum
  spectrum : Spectrum T
  generate : ∀ O B, G.net.alg O ≤ B ↔
    ∀ s : ℝ, stage T (planeNet G.net) s (sectionAt s (interior O)) ≤ B

/-- The translated horizontal sections have the same upper bounds. -/
theorem Dynamics.spacetime (h : Dynamics G T) (h' : Dynamics G' T')
    (hu : U G.vacuum = G'.vacuum)
    (he : ∀ X : Set ℂ, IsOpen X → represent U (planeNet G.net X) = planeNet G'.net X)
    (O : Set Point) : represent U (G.net.alg O) = G'.net.alg O := by
  have ht := intertwine_time h.covariant h'.covariant h.fixed h'.fixed h.spectrum h'.spectrum hu he
  have hm (s : ℝ) : moveUnitary U (translation T (slice s 0)) = translation T' (slice s 0) := by
    refine LinearIsometryEquiv.ext fun x => ?_
    change U (T.op (UniqueCFT.Geometry.Wedge.ofSpaceTime s 0 0) (U.symm x)) =
      T'.op (UniqueCFT.Geometry.Wedge.ofSpaceTime s 0 0) x
    rw [ht, U.apply_symm_apply]
  have hle (B : VonNeumannAlgebra K) : represent U (G.net.alg O) ≤ B ↔ G'.net.alg O ≤ B := by
    rw [represent_le, h.generate, h'.generate]
    refine forall_congr' fun s => ?_
    rw [← represent_le, stage, stage, represent_conjugate, he _ (section_open _ isOpen_interior), hm]
  exact le_antisymm ((hle _).mpr le_rfl) ((hle _).mp le_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Width.Intrinsic
