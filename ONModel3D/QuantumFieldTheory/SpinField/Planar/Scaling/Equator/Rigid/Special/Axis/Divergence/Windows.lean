module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Wedge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Vacuum.Chart
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.TimeMoment
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.TimeShift
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Boost.Windows
import Mathlib.Tactic.Ring

/-! The real axis windows of a transverse derivative on the physical
network. Only derivatives of compact tests have to be local. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence

open Filter MeasureTheory Set NonzeroQFT Vacuum Margin UniqueCFT.Cap
open Turn (Event origin)
open Critical.Rotation (EnergyPoint)
open NonGaussian.Harmonic.Spectrum (Law Radial)
open UniqueCFT.Modular UniqueCFT.Modular.Inclusion UniqueCFT.Geometry.Wedge UniqueCFT.Geometry.Sector
open UniqueCFT.Geometry.Cone (vertical)
open scoped ContDiff

variable {σ : Measure EnergyPoint} {P : QFTInfra.Foundation.Point 2 → ℝ} {q q' C C' : ℝ}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {J : Lp ℂ 2 σ →ₗᵢ[ℂ] E} {G : Ground E} {R : ℝ → Motion E}

theorem windows (K : Kinematics G) (hD : Sector.DiskLaw G)
    (hP : UniqueCFT.Entropy.Pulse.Propagates G.net)
    (hY : UniqueCFT.Entropy.Sector.Rays G)
    (hV : ∀ θ, R θ G.vacuum = G.vacuum)
    (hR : ∀ θ (V : Region), IsOpen V →
      conjugate (R θ) (G.net.alg V) = G.net.alg (rotate θ '' V))
    (hl : InNet G J) (h : Law P σ) (hr : Radial P) (hq : 0 < q)
    (hcap : σ.map Prod.fst ≤ ENNReal.ofReal C • Spectral.weight q) (i : Fin 2)
    (hq' : 0 < q') (hcap' : (column σ i).map Prod.fst ≤ ENNReal.ofReal C' • Spectral.weight q') :
    Transfer.Windows ((column σ i).map Prod.fst) (fun _ => network G)
      (fun a => Margin.vector (shiftedEmbedding (J.comp (raise σ i)) a)) := by
  have := h.locallyFinite
  have hw : ∀ V : Region, IsOpen V →
      conjugate (R Real.pi) (G.net.alg V) = G.net.alg (halfTurn '' V) := by
    simpa only [Turn.rotate_pi] using hR Real.pi
  let H := changeOrigin K (hV Real.pi) hw
  have hB := hl.transports h hr hq hcap H hV hR
  let I := J.comp (raise σ i)
  -- the window vector is the image of the derivative of the spacetime window
  have key (a : ℝ) (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (n : ℕ) :
      let w := spacetimeWindow (fun s => f (s-a)) n
      ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧ ∃ u : Lp ℂ 2 σ, ⇑u =ᵐ[σ] transform (along (side i) w) ∧
        smearedVector (shiftedEmbedding I a) f n = J u := by
    intro w
    have hg : ContDiff ℝ ∞ fun s => f (s-a) := hf.comp (contDiff_id.sub contDiff_const)
    have hgc : HasCompactSupport fun s => f (s-a) := hc.comp_homeomorph (Homeomorph.subRight a)
    have hs := spacetimeWindow_smooth hg n
    have hsc := spacetimeWindow_compact hgc n
    have hm := smearedTransform_memLp (joint_transform_memLp rfl hq' hcap' hg hgc) n
    refine ⟨hs,hsc,raise σ i (hm.toLp _),?_,?_⟩
    · exact raise_transform hs hsc i (hm.coeFn_toLp.trans
        (.of_forall fun z => (spacetimeWindow_transform _ n z).symm))
    · rw [smearedVector_shift,smearedVector,dite_eq_left hm]
      rfl
  have hloc (a d : ℝ) (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (n : ℕ)
      (hs : location a '' tsupport (spacetimeWindow f n) ⊆ cone (vertical (a+d))) :
      smearedVector (shiftedEmbedding I a) f n ∈ network G (cone (vertical (a+d))) := by
    obtain ⟨h₁,h₂,u,hu,he⟩ := key a f hf hc n
    rw [he]
    refine hl _ (isOpen_cone _) _ (side i) u h₁ h₂ hu ?_
    rw [← image_subset_iff,location_shift]
    exact hs
  refine Margin.windows (shiftedEmbedding I) rfl hq' hcap'
    (Vacuum.chart K hD hP hY (hV Real.pi) hw) (fun a d _ _ f hf hc n => hloc a d f hf hc n) ?_
  intro f hf hc _
  filter_upwards [eventually_gt_atTop 0] with d hd
  filter_upwards [eventually_gt_atTop 0] with a ha
  intro n hs
  have hmem := hloc a d f hf hc n hs
  obtain ⟨h₁,h₂,u,hu,he⟩ := key a f hf hc n
  rw [he] at hmem
  obtain ⟨hn,hv⟩ := window K H hB (fun t _ => Turn.standard H hV hR t) h.cone hq hcap
    (along_smooth h₁ (side i)) (along_compact h₂ (side i)) hu (add_pos ha hd) hmem
  have hval : (∫ z, z.1 * ‖transform (along (side i) (spacetimeWindow (fun s => f (s-a)) n)) z‖^2 ∂σ) =
      ∫ z, z.1 * ‖smearedTransform f n z‖^2 ∂column σ i := by
    rw [integral_column]
    refine integral_congr_ae (.of_forall fun z => ?_)
    dsimp only
    have h₃ : transform (spacetimeWindow (fun s => f (s-a)) n) z =
        smearedTransform (fun s => f (s-a)) n z := spacetimeWindow_transform _ n z
    have h₄ : ‖smearedTransform (fun s => f (s-a)) n z‖ = ‖smearedTransform f n z‖ := by
      rw [smearedTransform,smearedTransform,transform_translate,mul_assoc,norm_mul,
        norm_timePhaseSymbol,one_mul]
    rw [transform_along h₁ h₂,side_origin,norm_mul,h₃,h₄,norm_neg,norm_mul,Complex.norm_I,one_mul,
      Complex.norm_real,mul_pow,Real.norm_eq_abs,sq_abs]
    ring
  rw [hval] at hv
  dsimp only
  rw [he]
  exact ⟨hn,hv.finite,hv.wedgeForm⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Divergence
