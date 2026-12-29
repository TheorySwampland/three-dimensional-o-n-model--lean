module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Defect.Mark.Common
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Defect.Mark.Pressure

/-! The exterior estimate, uniform in the size of the surrounding
periodic lattice and in the real aperture weight. The same spatial
mark is used for all moments before taking the norm limit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Defect.Mark

open Filter Matrix Balance.Heat.Board
open Balance.Heat.Board.Pillow (Active surface outerLabels)
open Balance.Optimize (twice price)
open Pressure.Thermal.Pillow (alternate four)
open Scaling.Equator.Loop.Time.Light.Slab
open Scaling.Equator.Loop.Time.Light.Slab.Chess (period)
open scoped Classical Matrix.Norms.L2Operator

set_option synthInstance.maxSize 2048

private theorem positive {I : Type} [Fintype I] (V : Matrix I I ℝ) : (V * Vᵀ).PosSemidef := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact posSemidef_self_mul_conjTranspose V

variable {d a u c A C : ℕ+} {k : ℕ}

theorem small_trace (d a u c : ℕ+) (L l n : ℕ) (h : Matrix (Active d L n) (Active d L n) ℝ) :
    (small d a u c L l n h).trace = price (Pressure.Thermal.Stretch.outer d a u c L (2*l+1) n) h :=
  Pressure.Thermal.Stretch.panel_trace (surface (alternate d a) (alternate u c) fourᶜ) L l n
    (outerLabels d a u c L n) (twice (twice (twice h)))

theorem axis_of_even (ha : Even a.val) (he : k+1 = d.val+a.val) : Nonempty (Axis k d a) := by
  obtain ⟨i,hi⟩ := ha
  have hp := a.pos
  exact ⟨⟨⟨i,by omega⟩,show a.val = 2*i from by omega,he⟩⟩

set_option maxHeartbeats 1200000 in
theorem bound (D : Axis k d a) (U : Axis k u c) (j L l n : ℕ)
    (hx : d.val+A.val = 2*2^j*(k+1)) (hy : u.val+C.val = 2*2^j*(k+1))
    (h : Matrix (Active d L n) (Active d L n) ℝ) {p : ℝ}
    (hp : let m := 2*2^j; let N := period m k; Real.exp (p*(m:ℝ)^2) ≤ ‖Space.flat n N N‖) :
    (‖large d A u C L l n h‖ / ‖Flat.layer n (d+A) (u+C)‖^(2*(span L l).val))^4 ≤
      price (Pressure.Thermal.Stretch.outer d a u c L (2*l+1) n) h / Real.exp (8*((span L l).val:ℝ)*p) := by
  have hB : (large d A u C L l n h).PosSemidef := positive _
  have hC : (small d a u c L l n h).PosSemidef := positive _
  have he := Defect.Chess.normalized_bound hB hC (marks D U j L l n hx hy h) hp
  let N := period (2*2^j) k
  have hn : ‖Space.flat n N N‖ = ‖Flat.layer n (d+A) (u+C)‖ := by
    rw [show d+A = N from Subtype.ext hx,show u+C = N from Subtype.ext hy]
    exact (Space.flat_data n N N).2.1
  rw [← hn,← small_trace]
  exact he

theorem eventual (j L l : ℕ) (hd : k+1 = d.val+a.val) (hu : k+1 = u.val+c.val)
    (ha : Even a.val) (hc : Even c.val)
    (hx : d.val+A.val = 2*2^j*(k+1)) (hy : u.val+C.val = 2*2^j*(k+1))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ h : Matrix (Active d L n) (Active d L n) ℝ,
      (‖large d A u C L l n h‖ / ‖Flat.layer n (d+A) (u+C)‖^(2*(span L l).val))^4 ≤
      price (Pressure.Thermal.Stretch.outer d a u c L (2*l+1) n) h /
        Real.exp (8*((span L l).val:ℝ)*(((k+1:ℕ):ℝ)^2*Flat.pressure-δ)) := by
  obtain ⟨D⟩ := axis_of_even ha hd
  obtain ⟨U⟩ := axis_of_even hc hu
  filter_upwards [pressure j k hδ] with n hp h
  exact bound D U j L l n hx hy h hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Defect.Mark
