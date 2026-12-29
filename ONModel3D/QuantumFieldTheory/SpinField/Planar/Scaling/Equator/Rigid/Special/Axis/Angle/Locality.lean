module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Crossing.Recenter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Angle.Future
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Transfer.Diamond.Isometry.Cap

/-! The two null motions suffice for the angular comparison. For
each height use the localization of the embedding recentered there.
The original sector need not carry physical time translations. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Angle

open MeasureTheory Critical Collision Margin Vacuum UniqueCFT.Cap
open Critical.Rotation (EnergyPoint)
open NonGaussian.Harmonic.Spectrum (Law Radial)
open UniqueCFT.Modular UniqueCFT.Modular.Inclusion UniqueCFT.Geometry.Wedge UniqueCFT.Geometry.Sector
open QFTInfra.Foundation QFTInfra.WightmanAxiom Set
open Projection.Inversion (TwoPoint ordered)
open Transfer (diamond past physicalDiamond recenter)
open Projection (Inside)
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {G : Ground E} {R : ℝ → Motion E} {σ : Measure EnergyPoint}
    {J : Lp ℂ 2 σ →ₗᵢ[ℂ] E} {q B C Δ : ℝ}
    {τ : Measure ℝ} {P : Point 2 → ℝ}
    {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    {A : JointField 2 Y (Fin 2)}

theorem future_of_locality (K : Kinematics G) (hD : Sector.DiskLaw G)
    (hP : UniqueCFT.Entropy.Pulse.Propagates G.net)
    (hY : UniqueCFT.Entropy.Sector.Rays G)
    (hV : ∀ θ, R θ G.vacuum = G.vacuum)
    (hR : ∀ θ (V : Region), IsOpen V →
      conjugate (R θ) (G.net.alg V) = G.net.alg (rotate θ '' V))
    (hJ : Crossing.InNet G J)
    (h : Law P σ) (hr : Radial P) (hm : σ.map Prod.fst = τ) (hq : 0 < q)
    (hcap : τ ≤ ENNReal.ofReal B • Spectral.weight q)
    (hp : TwoPoint A Δ C) (hΔ : 0 ≤ Δ)
    (hleg : ∀ f g : RealTest, HasCompactSupport ⇑f → HasCompactSupport ⇑g →
      Integrable (ordered Δ C f g) ∧
      ⟪spectralLeg σ f, spectralLeg σ g⟫_ℂ = ∫ u, ordered Δ C f g u)
    (hd : ∀ D : Set (Point 2), D.Nonempty → IsOpen D →
      Dense (Submodule.span ℂ (Projection.windows (spectralLeg σ) D) : Set (Lp ℂ 2 σ)))
    (hclose : ∀ D : Set (Point 2),
      closure (Projection.windows (spectralLeg σ) D) = (realWindows σ D : Set (Lp ℂ 2 σ)))
    {F : RealTest} (hf : Projection.Inside Projection.Inversion.future F) :
    Projection.phaseFactor Δ • J (spectralLeg σ F) ∈
      (network G (wedgeCoordinates '' past 1)).symplComp := by
  have := h.locallyFinite
  have hw : ∀ V : Region, IsOpen V →
      conjugate (R Real.pi) (G.net.alg V) = G.net.alg (halfTurn '' V) := by
    simpa only [Turn.rotate_pi] using hR Real.pi
  let H := changeOrigin K (hV Real.pi) hw
  have hc := Vacuum.chart K hD hP hY (hV Real.pi) hw
  have hz (f : RealTest) (hf₀ : Inside (diamond 1 1) f) :
      ∀ᵐ b ∂volume.restrict (Ioi (1 : ℝ)),
        Projection.Axis.defect J (realWindows σ (past b))
          (network G (wedgeCoordinates '' past b)) (spectralLeg σ f) = 0 := by
    let x := spectralLeg σ f
    let z := fun a => recenter K H a (J x)
    let W (a b : ℝ) := verticalForm (network G) (z a) (a+b)
    have hfit (a b : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b) : Inside (diamond a b) f :=
      ⟨hf₀.1, fun y hy => ⟨(hf₀.2 hy).1.trans_le (add_le_add_left ha _),
        (hf₀.2 hy).2.trans_le (sub_le_sub hb le_rfl)⟩⟩
    have hh (a : ℝ) (ha : 1 ≤ a) :
        Constants (network G) (z a) ∧ Supports (network G) (z a) (a+1) (moment σ f) := by
      have hpos := add_pos (one_pos.trans_le ha) one_pos
      have hx := maps hJ (Transfer.diamond_open a 1) _
        (windows_subset_realWindows σ _ ⟨f,hfit a 1 ha le_rfl,rfl⟩)
      have hy := (Transfer.recenter_mem K H hpos _).mp hx
      have hj := hJ.recenter (Transfer.recenter_vacuum K H a) (Transfer.recenter_image K H a)
      have hB := hj.transports h hr hm hq hcap H hV hR
      dsimp only [z,x]
      rw [← Crossing.recentered_apply (a := a)] at hy ⊢
      have hcut := windowOf_compact hf₀.1
      exact general_shifted K H hB (fun t _ => Turn.standard H hV hR t) h.cone hpos hy
        ((windowOf_smooth f).continuous.integrable_of_hasCompactSupport hcut) hcut
        (spectralLeg_apply (read_memLp hm hq hcap hf₀.1)) (read_integrable hm hq hcap hf₀.1)
        (rapid hm hq hcap hf₀.1)
    have hphys (a b : ℝ) (ha : 1 ≤ a) (hb : 1 < b) :
        Endpoint (physicalDiamond G a b) (J x) ∧ form (physicalDiamond G a b) (J x) = W a b :=
      (Transfer.recenter_caps K H hc (hh a ha).1 (hh a ha).2).2 b hb
    let k := diagonalKernel x
    refine Transfer.window_defect (e := moment σ f) (d := first k (dilation Δ f))
      (c := first k (special Δ f)) hJ ?_ hphys ?_
    · intro a b ha hb
      have hab : 0 < a+b := add_pos (one_pos.trans_le ha) (one_pos.trans hb)
      have ho := Transfer.diamond_open a b
      have h₁ := hfit a b ha hb.le
      have hx : x ∈ realWindows σ (diamond a b) := windows_subset_realWindows σ _ ⟨f,h₁,rfl⟩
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
      exact (Transfer.recenter_caps K H hc (hh a ha).1 (hh a ha).2).1
  let L := fun b => network G (wedgeCoordinates '' past b)
  have hmono : Monotone L := by
    intro a b hab
    apply Vacuum.mono G
    apply Set.image_mono
    exact fun x hx => hx.trans_le (sub_le_sub hab le_rfl)
  exact Transfer.future_at_one_of_windows hleg hd hclose
    (fun b _ => maps hJ (Transfer.past_open b)) hz hmono hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Angle
