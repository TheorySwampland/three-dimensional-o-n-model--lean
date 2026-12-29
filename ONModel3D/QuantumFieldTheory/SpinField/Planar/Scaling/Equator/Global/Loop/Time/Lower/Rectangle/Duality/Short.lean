module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Duality.Short.Empty
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Duality.Thread.Rect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Stretch.Single

/-! The empty short column is bounded by the squared single-aperture partition. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality

open Recovery.Plane
open Balance.Heat.Board
open Balance.Heat.Board.Pillow (Active)
open Defect.Cell (board faces)
open Matrix
open scoped Classical

set_option synthInstance.maxSize 1024

set_option maxHeartbeats 800000 in
/-- The cylinder with no readings contributes at most the square of the
single-aperture value for the same boundary weight. -/
theorem short (d a b₀ c : ℕ+) (b k n : ℕ) (w : Matrix (Active d b n) (Active d b n) ℝ)
    {L m : ℕ} [NeZero m] (hL : 0 < L) (hl : k+b+k+1 = 2*L)
    (h : m = k+b+k+1+(k+b+k+1)+(k+b+k+1+(k+b+k+1))) :
    ∑ x, ∑ y, Thread.price w x * Thread.price w y *
      ∑ U : Space.Rect n m d b₀, Space.cylinder U *
        Space.cover (Thread.label d b k n h x) (Space.horizontal U false) *
        Space.cover (Thread.label d b k n h y) (Space.horizontal U true) ≤
      (Pressure.Thermal.Stretch.Single.value d a b₀ c b (2*k+1) n w)^2 := by
  have hz : (0 : ℤ).natAbs < L := hL
  have hsum := Thread.rect_sum d a b₀ c b k n w (fun _ _ => 1) hl h hz hz hz hz
  have hpulse (i : ℕ) (u v : (board d a b₀ c false).Tables n) :
      Side.pulse (board d a b₀ c false) n (fun _ _ => 1) L 0 0 0 0 i u v = 1 := by
    simp only [Side.pulse,ite_self,star_one,mul_one]
  have hre := congrArg Complex.re hsum
  simp only [hpulse,Finset.prod_const_one,mul_one,← Complex.ofReal_mul,← Complex.ofReal_sum,
    Complex.ofReal_re] at hre
  refine hre.symm.trans_le ((short_trace (board d a b₀ c false) n b k
    (faces d a b₀ c false b n) w L).trans_eq ?_)
  exact congrArg (fun x : ℝ => x^2)
    (Pressure.Thermal.Stretch.Single.value_panel d a b₀ c b n k w).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality
end
