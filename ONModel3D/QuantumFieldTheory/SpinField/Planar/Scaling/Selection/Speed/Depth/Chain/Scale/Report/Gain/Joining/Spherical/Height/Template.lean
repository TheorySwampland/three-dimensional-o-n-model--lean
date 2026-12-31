module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Height.Control
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Preparation

/-! Choose the inner lift before the dilation ratio and the outer lift after it. Both support annuli and the spectral height are arbitrary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

namespace Spherical

open Critical MeasureTheory QFTInfra.Foundation Stress
open Critical.Interaction (Kernel)
open Stress.Shear.Net
open Stress.Shear.Positive (vacuum)
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ : ℝ}

namespace Height

open Network.Flow Network.Eliminate
open Equator.Rigid (normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open ContinuousLinearMap (adjoint)
open Coordinate (synth read dual chart)
open scoped Ring

variable {p B L : ℝ} {κ : Type} [Fintype κ] [FiniteDimensional ℝ (low Q Δ p)]
    (s : Letter.Packet.Field.Radial.System Q Δ) (e : OrthonormalBasis κ ℝ (low Q Δ p))
    {f y : low Q Δ p →L[ℝ] space Q Δ}

open NonGaussian
open Recovery.Letter.Restart.Symmetry (Group3)
open Letter.Packet.Field.Annulus.Symmetry (action)

variable {a b u t ε : ℝ} {ν : Collision.State} {S : LatticeFamily} {f₀ : RealTest}

structure Lift (z : Spectrum Q Δ) (c : κ → Label a b →₀ ℝ) (ε : ℝ) : Prop where
  project : (low Q Δ p).orthogonalProjectionOnto.comp (realize e c Q Δ) = 1
  near : ‖realize e c Q Δ - (low Q Δ p).subtypeL‖ ≤ ε
  equivariant : ∀ (g : Group3) x, action z.system z.orthogonal g (realize e c Q Δ x) =
    realize e c Q Δ (bandTurn z.system z.orthogonal g x)

theorem lift (z : Spectrum Q Δ) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hf : f₀ ≠ 0) (hQ : Q ∈ clusterLaws ν S f₀)
    (ha : 0 < a) (hab : a < b) (hb : b < 1) (hε : 0 < ε) :
    ∃ c : κ → Label a b →₀ ℝ, Lift e z c ε := by
  obtain ⟨c,hc,hf'⟩ := rows e (Network.Template.dense_of_cluster hν hS hf hQ z.system
    ha hab hb) hε
  exact ⟨averaged z.system z.orthogonal e c,averaged_project z.system z.orthogonal e hc,
    averaged_near z.system z.orthogonal e hf',realize_turn z.system z.orthogonal e c⟩

theorem template (z : Spectrum Q Δ) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hf : f₀ ≠ 0) (hQ : Q ∈ clusterLaws ν S f₀)
    (hp : 0 ≤ p) (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    ∃ c : κ → Label a b →₀ ℝ, Lift e z c 1 ∧
      ∀ B : ℝ, 1 < B → ∀ u t : ℝ, 0 < u → u < t → t < 1 →
      ∃ d : κ → Label u t →₀ ℝ, Lift e z d (min (1/8) (B^p)⁻¹) ∧
        let f := realize e c Q Δ
        let y := realize e d Q Δ
        Function.Bijective ((low Q Δ p).orthogonalProjectionOnto.comp (synth e f)) ∧
        Function.Bijective ((read e (adjoint y)).comp (low Q Δ p).subtypeL) ∧
        ∀ L : ℝ, 0 ≤ L → 36*L ≤ B^p →
        Network.Flow.Control (radial (normalizedKernel Q) Δ B) (synth e f) (read e (adjoint y))
          (dual e f (adjoint y)) L := by
  obtain ⟨c,hc⟩ := lift e z hν hS hf hQ ha hab hb zero_lt_one
  refine ⟨c,hc,?_⟩
  intro B hB u t hu hut ht
  have hδ : 0 < min ((1:ℝ)/8) (B^p)⁻¹ :=
    lt_min (by norm_num) (inv_pos.mpr (Real.rpow_pos_of_pos (one_pos.trans hB) _))
  obtain ⟨d,hd⟩ := lift e z hν hS hf hQ hu hut ht hδ
  obtain ⟨h₁,h₂⟩ := bijective e hc.project hd.project
  exact ⟨d,hd,h₁,h₂,fun _ hL hβ =>
    Height.control z.system e hp hB hL hβ hc.project hc.near hd.near⟩

end Height

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
