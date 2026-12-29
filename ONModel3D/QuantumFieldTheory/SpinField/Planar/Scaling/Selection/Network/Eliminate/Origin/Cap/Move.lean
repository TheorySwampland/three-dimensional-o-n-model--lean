module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cube
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Norm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Shift
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Local
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Multiple.Lines
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Turn an exterior window into a positive cap by translating
between Kelvin inversions. Ordinary square norms are invariant along the path. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap

open MeasureTheory Critical QFTInfra.Foundation QFTInfra.CFT Stress
open Stress.Multiple.Expansion.Window
open Stress.Geometry (radius_pos radius_smul radius_sq)
open Stress.Insertion.Radial (inv_ne inv_radius inv_twice)
open scoped Topology

variable {ι : Type} (A : Table ι) (Δ S : ℝ)

def offset (S t : ℝ) : Point 2 := Pi.single 2 ((1-t)/S)

def transport (S t : ℝ) (x : Point 2) : Point 2 :=
  inversion (inversion x + offset S t)

/-- Translation of the inverted window, followed by inversion back to the exterior. -/
def move (t : ℝ) : Table ι :=
  ((A.invert Δ).place Δ unitWidth (offset S t)).invert Δ

abbrev path (t : ℝ) : Table ι := move A Δ S t

@[simp] theorem move_coeff (t : ℝ) (j : ι) :
    (move A Δ S t).coeff j = A.coeff j := rfl

@[simp] theorem move_length (t : ℝ) (j : ι) :
    ((move A Δ S t).term j).n = (A.term j).n := rfl

variable (hA : A.compact)
    (hsupport : ∀ j k x, x ∈ tsupport ⇑((A.term j).f k) → S < radius x ∧ x 0 ≠ 0)

include hA hsupport in
private theorem original_good : A.good := by
  intro j k
  exact ⟨hA j k, fun hz => (hsupport j k 0 hz).2 rfl⟩

theorem shifted_ne {x : Point 2} (hx : x 0 ≠ 0) (t : ℝ) :
    inversion x + offset S t ≠ 0 := by
  have hxn : x ≠ 0 := fun h => hx (congrFun h 0)
  intro he
  have hh := congrFun he (0 : Fin 3)
  simp only [offset, Pi.add_apply, Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2),
    add_zero, Pi.zero_apply, inversion, Pi.smul_apply, smul_eq_mul] at hh
  exact hx ((mul_eq_zero.mp hh).resolve_left
    (inv_ne_zero (pow_ne_zero _ (radius_pos hxn).ne')))

include hA hsupport in
private theorem placed_support (t : ℝ) (j : ι) (k : Fin (A.term j).n)
    {y : Point 2} (hy : y ∈ tsupport ⇑((((A.invert Δ).place Δ unitWidth
      (offset S t)).term j).f k)) :
    ∃ x ∈ tsupport ⇑((A.term j).f k), inversion x + offset S t = y := by
  have hg := original_good A S hA hsupport j k
  have hi := (kelvin_acts Δ).good hg
  obtain ⟨z, hz, he⟩ := placeTest_support Δ unitWidth (offset S t) hi.1 hy
  obtain ⟨x, hx, rfl⟩ := (kelvin_acts Δ).support hg hz
  change unitWidth.val • inversion x + offset S t = y at he
  exact ⟨x, hx, by simpa only [unitWidth, one_smul] using he⟩

include hA hsupport in
private theorem placed_good (t : ℝ) :
    ((A.invert Δ).place Δ unitWidth (offset S t)).good := by
  have hg := (original_good A S hA hsupport).invert Δ
  have hc := hg.compact.place Δ unitWidth (offset S t)
  intro j k
  refine ⟨hc j k, fun hz => ?_⟩
  obtain ⟨x,hx,he⟩ := placed_support A Δ S hA hsupport t j k hz
  exact shifted_ne S (hsupport j k x hx).2 t he

include hA hsupport in
theorem move_compact (t : ℝ) : (move A Δ S t).compact :=
  ((placed_good A Δ S hA hsupport t).invert Δ).compact

include hA hsupport in
theorem move_image (t : ℝ) (j : ι) (k : Fin (A.term j).n) {y : Point 2}
    (hy : y ∈ tsupport ⇑(((move A Δ S t).term j).f k)) :
    ∃ x ∈ tsupport ⇑((A.term j).f k), transport S t x = y := by
  obtain ⟨z,hz,he⟩ :=
    (kelvin_acts Δ).support (placed_good A Δ S hA hsupport t j k) hy
  obtain ⟨x,hx,rfl⟩ := placed_support A Δ S hA hsupport t j k hz
  exact ⟨x,hx,he⟩

include hA hsupport in
theorem move_one : move A Δ S 1 = A := by
  have hz : offset S 1 = 0 := by
    funext i
    simp [offset, Pi.single_apply]
  have hplace (B : Table ι) : B.place Δ unitWidth 0 = B := by
    have he : (fun j => (B.term j).place Δ unitWidth 0) = B.term :=
      funext fun j => Block.place_id (B.term j) Δ
    change Table.mk _ B.coeff = B
    exact congrArg (fun x => Table.mk x B.coeff) he
  rw [move, hz, hplace]
  exact Table.invert_twice (original_good A S hA hsupport) Δ

private theorem inverse_small {x : Point 2} {S : ℝ} (hS : 0 < S) (hx : S < radius x)
    (hn : x ≠ 0) : radius (inversion x) < 1/S := by
  rw [inv_radius hn, one_div]
  exact (inv_lt_inv₀ (radius_pos hn) hS).mpr hx

private theorem radius_offset (t : ℝ) (h : 0 ≤ (1-t)/S) :
    radius (offset S t) = (1-t)/S := by
  have he : offset S t = ((1-t)/S) • (axis 2 : Point 2) := by
    funext i
    by_cases hi : i = 2
    · subst i
      simp [offset, axis]
    · simp [offset, axis, Pi.single_eq_of_ne hi]
  rw [he, radius_smul h, Current.Multiple.radius_axis, mul_one]

theorem transport_radius (hS : 0 < S) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {x : Point 2} (hx : S < radius x) (h0 : x 0 ≠ 0) :
    S/2 < radius (transport S t x) := by
  let z := inversion x + offset S t
  have hxn : x ≠ 0 := fun h => h0 (congrFun h 0)
  have hz : z ≠ 0 := shifted_ne S h0 t
  have ho : radius (offset S t) ≤ 1/S := by
    rw [radius_offset S t (div_nonneg (sub_nonneg.mpr ht.2) hS.le)]
    exact div_le_div_of_nonneg_right (by linarith only [ht.1]) hS.le
  have hrad : radius z < 2/S := by
    refine (Current.Multiple.radius_triangle _ _).trans_lt ?_
    rw [show (2 : ℝ) / S = 1 / S + 1 / S by ring]
    exact add_lt_add_of_lt_of_le (inverse_small hS hx hxn) ho
  change S/2 < radius (inversion z)
  rw [inv_radius hz, show S/2 = (2/S)⁻¹ by field_simp]
  exact (inv_lt_inv₀ (div_pos (by norm_num) hS) (radius_pos hz)).mpr hrad

private theorem radius_add_axis (x : Point 2) (d : ℝ) :
    radius (x + Pi.single 2 d)^2 = radius x^2 + 2*d*x 2 + d^2 := by
  rw [radius_sq, radius_sq]
  let e : Point 2 := Pi.single 2 d
  change (∑ i : Fin 3, (x i + e i) * (x i + e i)) =
    (∑ i : Fin 3, x i * x i) + 2*d*x 2 + d^2
  simp only [Fin.sum_univ_three, e, Pi.single_eq_same,
    Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 2),
    Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 2), add_zero]
  ring

theorem transport_cap (hS : 0 < S) {x : Point 2} (hx : S < radius x)
    (h0 : x 0 ≠ 0) : S/2 < transport S 0 x 2 := by
  let v := inversion x
  let d := 1/S
  let z := v + Pi.single (2 : Fin 3) d
  have hxn : x ≠ 0 := fun h => h0 (congrFun h 0)
  have hz : z ≠ 0 := by
    simpa only [z, v, d, offset, sub_zero] using shifted_ne S h0 0
  have hd : 0 < d := one_div_pos.mpr hS
  have hvr : radius v < d := inverse_small hS hx hxn
  have hsq := pow_lt_pow_left₀ hvr (show 0 ≤ radius v by exact Real.sqrt_nonneg _)
    (by decide : 2 ≠ 0)
  have hg : radius z^2 < (2*d)*z 2 := by
    change radius (v + (Pi.single 2 d : Point 2))^2 < (2*d) * (v + (Pi.single 2 d : Point 2)) 2
    rw [radius_add_axis, Pi.add_apply, Pi.single_eq_same]
    nlinarith only [hsq]
  have hSd : S * d = 1 := by dsimp only [d]; field_simp
  have hc : transport S 0 x = inversion z := by simp only [transport,z,v,d,offset,sub_zero]
  rw [hc]
  change S/2 < (radius z ^ 2)⁻¹ * z 2
  rw [← div_eq_inv_mul, lt_div_iff₀ (pow_pos (radius_pos hz) _)]
  calc
    _ < S/2 * ((2*d) * z 2) := mul_lt_mul_of_pos_left hg (half_pos hS)
    _ = _ := by
      calc
        _ = (S*d) * z 2 := by ring
        _ = _ := by rw [hSd, one_mul]

include hA hsupport in
theorem move_support (hS : 0 < S) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (j : ι) (k : Fin (A.term j).n) {y : Point 2}
    (hy : y ∈ tsupport ⇑(((move A Δ S t).term j).f k)) : S/2 < radius y := by
  obtain ⟨x, hx, rfl⟩ := move_image A Δ S hA hsupport t j k hy
  exact transport_radius S hS ht (hsupport j k x hx).1 (hsupport j k x hx).2

include hA hsupport in
theorem move_cap (hS : 0 < S) (j : ι) (k : Fin (A.term j).n) {y : Point 2}
    (hy : y ∈ tsupport ⇑(((move A Δ S 0).term j).f k)) : S/2 < y 2 := by
  obtain ⟨x, hx, rfl⟩ := move_image A Δ S hA hsupport 0 j k hy
  exact transport_cap S hS (hsupport j k x hx).1 (hsupport j k x hx).2

variable [Fintype ι] {μ : FieldLaw 2}

private theorem square_place {B : Table ι} {Δ : ℝ}
    (hm : WardMoments μ) (hc : ConformalLaw μ Δ) (hb : B.compact) (z : Point 2) :
    (∫ φ, ((B.place Δ unitWidth z).value φ)^2 ∂μ.toMeasure) =
      ∫ φ, (B.value φ)^2 ∂μ.toMeasure := by
  simp_rw [sq, ← Table.value_join]
  rw [Table.place, ← Table.map_join]
  exact Table.expectation_place hm hc (hb.join hb) unitWidth z

include hA hsupport in
theorem move_l2 (hm : WardMoments μ) (hc : ConformalLaw μ Δ) (t : ℝ) :
    Cube.l2 μ.toMeasure (move A Δ S t).value = Cube.l2 μ.toMeasure A.value := by
  unfold Cube.l2 move
  rw [Table.square_invert hm hc (placed_good A Δ S hA hsupport t),
    square_place hm hc ((original_good A S hA hsupport).invert Δ).compact,
    Table.square_invert hm hc (original_good A S hA hsupport)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap
end
