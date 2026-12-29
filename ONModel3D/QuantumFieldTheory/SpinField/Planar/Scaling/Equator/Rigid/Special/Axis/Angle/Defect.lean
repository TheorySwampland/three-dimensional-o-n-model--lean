module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Angle.Baseline
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Diamond.Reduction.Form

/-! For every real test in the unit diamond, the two finite-diamond
readings imply zero graph defect on almost every limiting past cone. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Angle

open MeasureTheory Filter Critical Collision Margin Vacuum
open Critical.Rotation (EnergyPoint)
open NonGaussian.Harmonic.Spectrum (Law Radial)
open UniqueCFT.Modular.Inclusion (Ground Kinematics StandardAt)
open UniqueCFT.Geometry.Wedge (ofSpaceTime Translation Motion conjugate)
open UniqueCFT.Geometry.Sector (cone wedge)
open UniqueCFT.Geometry.Cone (vertical)
open Transfer (diamond physicalDiamond)
open Projection (Inside)
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {G : Ground E} {T : Translation E} {σ : Measure EnergyPoint}
    {J : Lp ℂ 2 σ →ₗᵢ[ℂ] E} {a b q B C Δ : ℝ} {n : ℕ}
    {τ : Measure ℝ} {P : QFTInfra.Foundation.Point 2 → ℝ}

open QFTInfra.Foundation QFTInfra.WightmanAxiom Set
open Projection.Inversion (TwoPoint ordered)
open Transfer (past)
open scoped InnerProductSpace

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    {A : JointField 2 Y (Fin 2)}

theorem defect (K : Kinematics G) (H : Shift G) (hJ : Crossing.InNet G J)
    (ht : T.Covariant G.net.alg) (hΩ : ∀ s, T.op (ofSpaceTime s 0 0) G.vacuum = G.vacuum)
    (hmove : ∀ s x, J (timePhase s x) = T.op (ofSpaceTime s 0 0) (J x))
    (hB : Boost.Transports G J)
    (hs : ∀ t > (0:ℝ), ∀ θ, StandardAt (G.net.alg (wedge t 0 θ)) G.vacuum)
    (hc : Chart (network G)) (h : Law P σ) (hm : σ.map Prod.fst = τ) (hq : 0 < q)
    (hcap : τ ≤ ENNReal.ofReal B • Spectral.weight q)
    (hp : TwoPoint A Δ C) (hΔ : 0 ≤ Δ)
    (hleg : ∀ f g : RealTest, HasCompactSupport ⇑f → HasCompactSupport ⇑g →
      Integrable (ordered Δ C f g) ∧
      ⟪spectralLeg σ f, spectralLeg σ g⟫_ℂ = ∫ u, ordered Δ C f g u)
    (hd : ∀ D : Set (Point 2), D.Nonempty → IsOpen D →
      Dense (Submodule.span ℂ (Projection.windows (spectralLeg σ) D) : Set (Lp ℂ 2 σ)))
    (hclose : ∀ D : Set (Point 2),
      closure (Projection.windows (spectralLeg σ) D) = (realWindows σ D : Set (Lp ℂ 2 σ)))
    (F : RealTest) (hf : Inside (diamond 1 1) F) :
    ∀ᵐ b ∂volume.restrict (Ioi (1 : ℝ)),
      Projection.Axis.defect J (realWindows σ (past b))
        (network G (wedgeCoordinates '' past b)) (spectralLeg σ F) = 0 := by
  have := h.locallyFinite
  let x := spectralLeg σ F
  let z := fun a => T.op (ofSpaceTime a 0 0) (J x)
  let W (a b : ℝ) := verticalForm (network G) (z a) (a+b)
  have hfit (a b : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b) : Inside (diamond a b) F := by
    refine ⟨hf.1,fun y hy => ?_⟩
    obtain ⟨hl,hr⟩ := hf.2 hy
    exact ⟨hl.trans_le (add_le_add_left ha _),hr.trans_le (sub_le_sub hb le_rfl)⟩
  have hh (a : ℝ) (ha : 1 ≤ a) :=
    window K H hJ ht hΩ hmove hB hs h hm hq hcap ha (hfit a 1 ha le_rfl)
  have hphys (a b : ℝ) (ha : 1 ≤ a) (hb : 1 < b) :
      Endpoint (physicalDiamond G a b) (J x) ∧ form (physicalDiamond G a b) (J x) = W a b :=
    (caps ht hΩ hc (hh a ha).1 (hh a ha).2).2 b hb
  let k := diagonalKernel x
  refine Transfer.window_defect (e := moment σ F) (d := first k (dilation Δ F))
    (c := first k (special Δ F)) hJ ?_ hphys ?_
  · intro a b ha hb
    have hab : 0 < a+b := add_pos (one_pos.trans_le ha) (one_pos.trans hb)
    have ho := Transfer.diamond_open a b
    have h₁ := hfit a b ha hb.le
    have hx : x ∈ realWindows σ (diamond a b) := windows_subset_realWindows σ _ ⟨F,h₁,rfl⟩
    have ht' := (hphys a b ha hb).1
    have hA : Endpoint (realWindows σ (diamond a b)) x :=
      ⟨standard hJ ho (hd _ (Transfer.diamond_nonempty hab) ho) ht'.standard,
        finite_of_map (maps hJ ho) hx ht'.finite⟩
    exact ⟨hA,baseline hm hq hcap hp hΔ hleg (hclose _) hab h₁ hA⟩
  · intro a ha
    have he : (fun u => W a (u-a)) = verticalForm (network G) (z a) := by
      funext u
      simp [W]
    rw [he]
    exact (caps ht hΩ hc (hh a ha).1 (hh a ha).2).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Angle
