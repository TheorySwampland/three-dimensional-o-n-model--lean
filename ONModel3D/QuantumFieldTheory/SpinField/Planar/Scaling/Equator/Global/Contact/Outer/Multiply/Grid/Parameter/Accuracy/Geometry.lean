module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Grid.Parameter.Forecast
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Grid.Cut.Choose
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Grid.Gain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Grid.Slit.Square
import Mathlib.Tactic.Ring

/-! The finite grid cover and its missing strips in the original plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Grid.Parameter

open Critical Set UniqueCFT.Entropy
open Equator.Plane (place)
open Loop.Time.Lower.Contact (squareUnion_window)
open Loop.Time.Lower.Surface (fixed_test)
open Loop.Time.Light.Plane (samplePoint)
open Recovery.Plane.Contact (planePosition)
open Recovery.Plane.Footprint.Exterior.Grid (Cell Cover lower inset_anti)

variable {K E : Set ℂ} (g : Collar K E)

theorem Collar.B_window (u : ℝ) : Sweep.Window (g.B u) :=
  ⟨(g.B_closed u).measurableSet,(squareUnion_window g.centers (g.bufferRadius u)).bounded.closure⟩

theorem Collar.D_window (u : ℝ) : Sweep.Window (g.D u) :=
  squareUnion_window g.centers (g.outerRadius u)

def Collar.bufferCover (u : ℝ) (m : ℕ) : Cover (g.B u) :=
  Cover.ofBounded (g.B_window u).bounded (side m) (side_pos m)

theorem axes_of_centers {m : ℕ} {s : Finset Cell} {q : Fin 2} {c : ℝ}
    (hc : c ∈ Grid.centers (side m) s q) : c ∈ gridAxes := by
  rcases Finset.mem_union.mp hc with hc|hc
  · obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hc
    exact ⟨(m,p q),mul_comm _ _⟩
  · obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hc
    refine ⟨(m,p q+1),?_⟩
    change side m * ((p q+1 : ℤ):ℝ) = lower (side m) p q + side m
    rw [Int.cast_add,Int.cast_one,lower]
    ring

theorem Collar.buffer_avoids_axes {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1)
    (haxes : u ∉ g.aligned gridAxes) (m : ℕ) :
    Slit.AvoidsFaces (Grid.centers (side m) (g.bufferCover u m).cells) g.centers (g.bufferRadius u) := by
  apply Slit.avoidsFaces_of_face
  intro z hz q upper hc
  exact g.faceCoord_notMem hu haxes hz q upper (axes_of_centers hc)

theorem tiles_subset_zero (m : ℕ) {q : ℝ} (hq : 0 ≤ q) (s : Finset Cell) :
    tiles (side m) q s ⊆ tiles (side m) 0 s := by
  intro x hx
  obtain ⟨p,hp,hx⟩ := mem_tiles.mp hx
  exact mem_tiles.mpr ⟨p,hp,inset_anti _ _ hq hx⟩

theorem Collar.buffer_missing_band {u q : ℝ} (m : ℕ) :
    g.B u \ tiles (side m) q (g.bufferCover u m).cells ⊆
      g.B u ∩ Slit.band (Grid.centers (side m) (g.bufferCover u m).cells) q :=
  fun _ hx => ⟨hx.1,missing_center (g.bufferCover u m) hx⟩

theorem raised_aligned {t : ℕ → ℝ} {a : ℕ → Spacing}
    (he : ∀ i, (a i).val = (Real.exp (t i))⁻¹)
    {U : Set ℂ} (hU : Sweep.Window U) (i : ℕ) :
    (↑(raised (sites t alignedPose U i)) : Set Site) =
      Recovery.Plane.Footprint.Exterior.Grid.sites (a i) U := by
  have hposition (x : Sweep.Site) : samplePoint t i x = planePosition (a i) x := by
    rw [samplePoint,Real.exp_neg,← he i]
    apply Complex.ext
    · rw [Complex.smul_re,Sweep.embed_re,smul_eq_mul]
      rfl
    · rw [Complex.smul_im,Sweep.embed_im,smul_eq_mul]
      rfl
  have hset : (↑(sites t alignedPose U i) : Set Sweep.Site) = planePosition (a i) ⁻¹' U := by
    ext x
    exact (fixed_test (t := t) hU i 0 x).trans (by rw [hposition]; rfl)
  rw [raised,Finset.coe_image,hset]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Grid.Parameter
end
