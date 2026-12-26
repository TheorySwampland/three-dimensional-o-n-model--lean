module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Coordinate.Radius
import Mathlib.Tactic

/-! The product of the radius coordinates and its positive Jacobian. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Coordinate

open Set Matrix

variable {ι : Type*} {d x : ι → ℝ} {b : ℝ}

def box (d : ι → ℝ) : Set (ι → ℝ) := interior (Icc 0 d)

def encode (b : ℝ) (d : ι → ℝ) : (ι → ℝ) → ι → ℝ := Linear.coord (axis b ∘ d)

def decode (b : ℝ) (d : ι → ℝ) : (ι → ℝ) → ι → ℝ := Linear.coord (radius b ∘ d)

theorem isOpen_box (d : ι → ℝ) : IsOpen (box d) := isOpen_interior

theorem encode_apply (b : ℝ) (d x : ι → ℝ) (i : ι) : encode b d x i = axis b (d i) (x i) := rfl

theorem decode_apply (b : ℝ) (d z : ι → ℝ) (i : ι) : decode b d z i = radius b (d i) (z i) := rfl

theorem encode_decode (hb : 0 < b) (hd : ∀ i, 0 < d i) (z : ι → ℝ) :
    encode b d (decode b d z) = z := funext fun i => axis_radius hb (hd i) (z i)

theorem decode_injective (hb : 0 < b) (hd : ∀ i, 0 < d i) : Function.Injective (decode b d) :=
  Function.LeftInverse.injective (encode_decode hb hd)

variable [Fintype ι]

def weight (b : ℝ) (d z : ι → ℝ) : ℝ := ∏ i, speed b (d i) (z i)

theorem weight_pos (hb : 0 < b) (hd : ∀ i, 0 < d i) (z : ι → ℝ) :
    0 < weight b d z := Finset.prod_pos fun i _ => speed_pos hb (hd i) _

theorem weight_le_one (hb : 0 < b) (hd : ∀ i, 0 < d i) (z : ι → ℝ) :
    weight b d z ≤ 1 := by
  exact Finset.prod_le_one₀ (fun i _ => (speed_pos hb (hd i) (z i)).le)
    (fun i _ => speed_le_one hb (hd i) (z i))

theorem mem_box : x ∈ box d ↔ ∀ i, x i ∈ Ioo 0 (d i) := by
  rw [box, ← Set.pi_univ_Icc, interior_pi_set finite_univ]
  simp [Set.mem_pi, interior_Icc]

theorem decode_mem (hb : 0 < b) (hd : ∀ i, 0 < d i) (z : ι → ℝ) : decode b d z ∈ box d :=
  mem_box.mpr fun i => radius_mem hb (hd i) _

theorem decode_encode (hb : 0 < b) (hx : x ∈ box d) : decode b d (encode b d x) = x :=
  funext fun i => radius_axis hb (mem_box.mp hx i)

theorem range_decode (hb : 0 < b) (hd : ∀ i, 0 < d i) : Set.range (decode b d) = box d :=
  Set.ext fun x => ⟨by rintro ⟨z, rfl⟩; exact decode_mem hb hd z,
    fun hx => ⟨_, decode_encode hb hx⟩⟩

theorem lipschitz_decode (hb : 0 < b) (hd : ∀ i, 0 < d i) :
    LipschitzWith 1 (decode b d) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one, one_mul]
  exact (chart hb hd).dist_coord_le x y

theorem continuous_decode (hb : 0 < b) (hd : ∀ i, 0 < d i) : Continuous (decode b d) :=
  (lipschitz_decode hb hd).continuous

variable [DecidableEq ι]

theorem hasFDerivAt_decode (hb : 0 < b) (hd : ∀ i, 0 < d i) (z : ι → ℝ) :
    HasFDerivAt (decode b d) (Linear.lin (diagonal (fun i => speed b (d i) (z i)))) z :=
  Linear.hasFDerivAt_coord (w := radius b ∘ d) (d := speed b ∘ d) fun i =>
    hasDerivAt_radius hb (hd i) (z i)

theorem det_decode (hb : 0 < b) (hd : ∀ i, 0 < d i) (z : ι → ℝ) :
    (fderiv ℝ (decode b d) z).det = weight b d z := by
  rw [(hasFDerivAt_decode hb hd z).fderiv, Linear.lin_det, det_diagonal, weight]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Coordinate
