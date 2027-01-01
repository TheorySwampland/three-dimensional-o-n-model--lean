module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Power.Shift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Two consequences for bounded point approximants. At a fixed exact site
they approach every smaller test window. A unit cell can be rounded by two. -/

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
variable {r' : Spacing}

include s hg in
theorem point_window (hu : UnitTwoPoint K δ) (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (hψ : Pack.Probe Q ψ) (hr : r.val ≤ r'.val) (hr' : 64*r'.val ≤ R)
    (hy : 8*radius (x-y) ≤ R) (hD : 0 < D) (hC : 1 ≤ C) (hw : D ≤ C * R)
    (i : Fin 2) (h : Close μ W δ ψ ℓ σ L) (hL : 0 ≤ L) (hσ : 0 < σ) (hσ' : σ ≤ 1) :
    Second μ.toMeasure (point μ W δ ℓ D x r i y R -
      shadow μ (smooth ψ δ D x r' i) y R) ((C*L+2560*C)*(r'.val/R)^σ) := by
  have hp : Pivot x y r'.val R := ⟨r'.property,hr',hy⟩
  have hx : radius (x-x) ≤ r'.val := by
    simpa [Critical.Interaction.radius] using (show 0 ≤ r'.val from r'.property.le)
  exact point_shift s hg hu hd hd' hψ hp hx hr hx le_rfl hy hD hC hw i h hL hσ hσ'

include s hg in
theorem point_rounded (hu : UnitTwoPoint K δ) (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (hψ : Pack.Probe Q ψ) (hr : r.val ≤ 1) (hR : 128 ≤ R)
    (hy : radius (x-y) ≤ 2) (hD : 0 < D) (hC : 1 ≤ C) (hw : D ≤ C * R)
    (i : Fin 2) (h : Close μ W δ ψ ℓ σ L) (hL : 0 ≤ L) (hσ : 0 < σ) (hσ' : σ ≤ 1) :
    Second μ.toMeasure (point μ W δ ℓ D x r i y R -
      shadow μ (smooth ψ δ D y unit i) y R) ((C*L+2560*C)*(2/R)^σ) := by
  have h₀ : radius (y-y) = 0 := by simp [Critical.Interaction.radius]
  have hp : Pivot y y 2 R := ⟨by norm_num,by linarith only [hR],by linarith! only [hR,h₀]⟩
  exact point_shift s hg hu hd hd' hψ hp hy (hr.trans (by norm_num))
    (h₀.trans_le (by norm_num)) (by norm_num [unit])
    (by linarith only [hR,hy]) hD hC hw i h hL hσ hσ'

theorem zoom_pos (n : ℕ) : 0 < (zoom n).val := (zoom n).property

theorem zoom_small (n : ℕ) : (zoom n).val ≤ 1 :=
  inv_le_one_of_one_le₀ (by simp : (1:ℝ) ≤ (n:ℝ)+1)

theorem zoom_mono {n m : ℕ} (h : n ≤ m) : (zoom m).val ≤ (zoom n).val :=
  (inv_anti₀ (by positivity : 0 < (n:ℝ)+1) (add_le_add (Nat.cast_le.mpr h) le_rfl))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData
end
