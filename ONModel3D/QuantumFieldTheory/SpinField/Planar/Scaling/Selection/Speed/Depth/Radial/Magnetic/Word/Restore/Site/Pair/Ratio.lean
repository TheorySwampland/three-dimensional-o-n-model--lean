module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Pair.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Kernel.Pair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Recover the observed magnetic unit from two disjoint physical balls.
The comparison uses the one fixed positive coefficient for both colors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData

open Critical Reference MeasureTheory Filter
open QFTInfra.Foundation (Point)
open Recovery.Letter Recovery.Layer.Match
open Recovery.Strong.Magnetic (info info_le)
open Letter.Packet.Field.Annulus (band within beyond)
open Letter.Packet.Field.Plane.Vertex (affine)
open Chain.Scale.Report.Gain.Joining
open Meet.Marker (Second)
open Meet.Calibration (square_eq second_of_norm)
open scoped Topology Classical

variable {μ : FieldLaw 2} {δ C : ℝ}
    {x y : Point 2} {r : Spacing} {R : ℝ}
    {f g : Field 2 → ℝ}

open Critical.Interaction (Kernel radius)
open Spherical Spherical.Cell
open Recovery.Letter.Restart.Symmetry (Group3 bits)
open Letter.Packet.Field (Inside Near FiniteReadout)
open Letter.Packet.Sensor (Approaches)

variable {K : Kernel 2} {G : Reference.Source}
    {A : Type} [Fintype A] {U W : Reader (A × Tag.Bits)} {ψ : RealTest} {i : Fin 2}
    {p c a b lo hi : ℝ} {ρ : Group3 →* Equiv.Perm A}
    (s : Data μ K δ) (hg : Reference.Generates G μ)

open Stress.Multiple.Expansion.Window (placeTest)
open Meet.Calibration (add multiply enlarge)

variable {Q : FieldLaw 2} {D σ ℓ L B : ℝ}

open Critical.Interaction (UnitTwoPoint)
open Recovery.Strong.Magnetic (info_mono)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Network.Diagram (radius_triangle radius_distance_comm)
open Product (Markov)
open Letter.Packet.Field.Annulus (pair)
variable {x' y' : Point 2} {R' : ℝ}

open Meet.Calibration (Ratio ratio_pair)

theorem two_inside (hR : 128 ≤ R) (hw : 4*R ≤ D) (hx : |radius (x-y)-D| ≤ 1) :
    R+R ≤ radius (x-y) := by linarith only [hR,hw,(abs_le.mp hx).1]

theorem motif_local (ht : Meet.Restart.Tight W) (hR : 128 ≤ R) (x : Point 2) (i : Fin 2) :
    Measurable[info (within x R)] (motif W δ x unit i) :=
  (local_motif ht).mono (info_mono (nearby_support
    (by norm_num [unit]; linarith only [hR]) (same_near x (by linarith only [hR])))) le_rfl

theorem smooth_local (hψ : Pack.Probe Q ψ) (hR : 128 ≤ R)
    (δ D : ℝ) (x : Point 2) (i : Fin 2) :
    Measurable[info (within x R)] (smooth ψ δ D x unit i) :=
  local_smooth hψ (by norm_num [unit]; linarith only [hR]) (same_near x (by linarith only [hR])) _ _ _

include s hg in
theorem pair_ratio (hu : UnitTwoPoint K δ) (hψ : Pack.Probe Q ψ)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1) (hC : 1 ≤ C) (hL : 0 ≤ L)
    (hσ : 0 < σ) (hσ' : σ ≤ 1) (hℓ : 0 < ℓ) (h : Close μ W δ ψ ℓ σ L)
    (ht : Meet.Restart.Tight W) (hm : Markov μ)
    (hR : 128 ≤ R) (h₀ : 4*R ≤ D) (hw : D ≤ C * R)
    (hx : |radius (x-y)-D| ≤ 1)
    (hs : pairBound C L * accuracy R σ ≤ 1/2) (i : Fin 2) :
    Ratio (Real.sqrt (∫ ω, motif W δ x unit i ω * motif W δ y unit i ω ∂μ.toMeasure))
      (ℓ / D^δ) (pairBound C L * accuracy R σ) := by
  have hr : 0 < R := by linarith only [hR]
  have hD : 0 < D := by linarith only [hr,h₀]
  have h₁ := two_inside hR h₀ hx
  have he := accuracy_range hR hσ hσ'
  have h₂ (u : Point 2) := test_bound s hg hu hψ hd hd' hC hL hR hD hw u i
  have h₃ (u : Point 2) := h.leg hd hd' hC hL hσ hR hD hw u i
  refine ratio_pair (div_pos hℓ (Real.rpow_pos_of_pos hD _)) (leg_nonneg hC hL)
    ((div_nonneg (by norm_num) hr.le).trans he.1) he.2 (h₂ x) (h₂ y)
    (h₃ x) (h₃ y) ?_ hs ?_
  · rw [pair_projected hm hr hr h₁ (smooth_mem s _ _ _ _ _) (smooth_mem s _ _ _ _ _)
      (smooth_local hψ hR _ _ _ _) (smooth_local hψ hR _ _ _ _)]
    refine (smooth_pair s hu hd hd' hψ (by linarith only [hr,h₀,hR]) hx i).trans ?_
    have hdR : 1 / D ≤ 2 / R := (div_le_div_iff₀ hD hr).mpr (by linarith only [hr,h₀])
    exact (show (192:ℝ) / D = 192*(1/D) by ring).trans_le
      (mul_le_mul_of_nonneg_left (hdR.trans he.1) (by norm_num))
  exact (pair_projected hm hr hr h₁ (motif_mem _ _ _ _ _) (motif_mem _ _ _ _ _)
    (motif_local ht hR _ _) (motif_local ht hR _ _)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData
end
