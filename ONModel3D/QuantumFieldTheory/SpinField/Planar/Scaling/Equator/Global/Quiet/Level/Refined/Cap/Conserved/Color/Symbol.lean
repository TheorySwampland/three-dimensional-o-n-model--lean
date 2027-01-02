module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Color.Sign
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Ray.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Ray.Channel
import Mathlib.Tactic.Ring

/-! The highest derivative of one magnetic leg still pairs to zero with the other colour, including at the central insertion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Color

open Critical QFTInfra.Foundation QFTInfra.CFT Filter
open Stress (Tensor magneticExtension magneticExtension_spin)
open Stress.Geometry
open Stress.Insertion.Radial
open Equator.Rigid (normalizedKernel normalizedLaw)
open Selection.Network.Flow (Spectrum)
open Selection.Letter.Packet.Field.Radial (System)
open Selection.Letter.Packet.Field.Annulus.Symmetry (Internal factor factor_append kernel_sign)
open scoped Topology ContDiff RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ d : ℝ} {m i : Fin 2} {n k : ℕ}
    {x : Point 2} {y : Config 2 n} (s : System Q Δ) (h : Spectrum Q Δ)
local notation "G₀" => magneticExtension (normalizedKernel Q)


open Stress.WardFlux (magneticState magneticState_inner magnet single_distinct)
open Ray (channel Symbol read_re read_im jet)

include s h in
theorem cross_center {l : Fin 1 → Fin 2} (hl : l 0 ≠ m) {z : Config 2 1} (hz : Good z)
    (hx : radius x < 1) :
    ⟪magneticState s.geometry.conformal m x,state G₀ Δ l z⟫ = 0 := by
  have he := zero s h (factor_cross hl) (single_distinct hx hz)
  rw [spin,Fin.comp_cons] at he
  rw [magneticState_inner s.geometry.conformal m l hx hz,magnet,he,mul_zero]

include h in
theorem symbol {u v : Space G₀ Δ} (H : Symbol s.geometry.conformal m k u v) :
    u ∈ channel G₀ Δ m ∧ v ∈ channel G₀ Δ m := by
  have he (l : Fin 1 → Fin 2) (hl : l 0 ≠ m) (z : Config 2 1) (hz : Good z) :
      Ray.read u v (state G₀ Δ l z) = 0 := by
    let f (p : Point 2) := (⟪magneticState s.geometry.conformal m p,state G₀ Δ l z⟫:ℂ)
    have hg : f =ᶠ[𝓝 0] fun p => (0:ℂ) * f p := by
      filter_upwards [continuous_radius.continuousAt.eventually_lt_const
        (by simp [radius] : radius (0:Point 2) < 1)] with p hp
      rw [zero_mul]
      exact (congrArg Complex.ofReal (cross_center s h hl hz hp)).trans Complex.ofReal_zero
    have hs : ContDiffAt ℝ ∞ f 0 := Ray.smooth_inner
      (Stress.WardFlux.magneticState_smooth s.geometry.conformal m (by simp [radius])) _
    rw [H,(Ray.congr_jet _ _ _ hg).eq_of_nhds,Ray.constant_mul _ _ _ _ hs,zero_mul]
  constructor
  · intro l hl z hz
    rw [← read_re _ v,he _ hl _ hz,Complex.zero_re]
  intro l hl z hz
  rw [← read_im u,he _ hl _ hz,Complex.zero_im]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved.Color
end
