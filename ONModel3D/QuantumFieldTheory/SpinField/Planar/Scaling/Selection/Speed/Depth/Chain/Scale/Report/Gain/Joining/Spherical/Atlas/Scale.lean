module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Flip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Cover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Intermediate.Scale
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp

/-! The reflection-compatible enumeration, microscopic radius and
larger radius used for the truncated first response. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open QFTInfra.Foundation (Point radius)
open WithLp Matrix
open scoped RealInnerProductSpace ContDiff Topology Classical

open Filter Reference.Intermediate

structure Resolution where
  N : ℕ
  b : ℕ
  k : ℕ
  hN : 0 < N
  hb : 1 < b

namespace Resolution

variable (s : Resolution)

def width (m : ℕ) := s.N * s.b ^ m

def count (m : ℕ) := Atlas.count (s.width m)

def center (m : ℕ) (i : Fin (s.count m)) := (number (s.width m) i).center

def pair (m : ℕ) : Equiv.Perm (Fin (s.count m)) :=
  (number (s.width m)).trans
    ((Function.Involutive.toPerm Cell.mirror Cell.mirror_mirror).trans (number (s.width m)).symm)

def side (m : ℕ) := Finset.univ.filter fun i => s.center m i ∈ half

def fine (m : ℕ) : ℝ := 4 / s.width m

def radius (m : ℕ) : ℝ := (4 / (s.N:ℝ)) * ((s.b:ℝ)⁻¹) ^ (tail s.k m)

theorem width_pos (m : ℕ) : 0 < s.width m :=
  Nat.mul_pos s.hN (pow_pos (zero_lt_one.trans s.hb) m)

theorem count_eq (m : ℕ) : (s.count m:ℝ) = 8*(2*(s.N:ℝ))^3*((s.b:ℝ)^3)^m := by
  unfold count Atlas.count width
  push_cast
  rw [← mul_assoc 2,mul_pow,← pow_mul,← pow_mul,mul_comm m]
  ring

theorem fine_pos (m : ℕ) : 0 < s.fine m := div_pos (by norm_num) (Nat.cast_pos.mpr (s.width_pos m))

theorem fine_le (m : ℕ) : s.fine m ≤ s.radius m := by
  have hb : (1:ℝ) ≤ s.b := by exact_mod_cast s.hb.le
  rw [fine,width,Nat.cast_mul,Nat.cast_pow,← div_div,radius,inv_pow,← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_right₀ hb (Nat.div_le_self _ _))

theorem pos (m : ℕ) : 0 < s.radius m := (s.fine_pos m).trans_le (s.fine_le m)

theorem shrinks : Tendsto (fun m : ℕ => (m:ℝ)^2 * s.radius m + s.radius m) atTop (𝓝 0) := by
  have hb : (1:ℝ) < s.b := by exact_mod_cast s.hb
  have ht := (Reference.Intermediate.radius s.k (inv_nonneg.mpr (Nat.cast_nonneg _))
    (inv_lt_one_of_one_lt₀ hb)).const_mul (4/(s.N:ℝ))
  rw [mul_zero] at ht
  refine ht.congr fun m => ?_
  unfold radius
  ring

theorem center_unit (m : ℕ) (i : Fin (s.count m)) : ‖s.center m i‖ = 1 :=
  Cell.center_norm _

theorem pair_eq (m : ℕ) (i : Fin (s.count m)) :
    number (s.width m) (s.pair m i) = (number (s.width m) i).mirror :=
  (number (s.width m)).apply_symm_apply _

theorem square (m : ℕ) : Function.Involutive (s.pair m) := by
  intro i
  apply (number (s.width m)).injective
  rw [pair_eq,pair_eq,Cell.mirror_mirror]

theorem center_pair (m : ℕ) (i : Fin (s.count m)) :
    s.center m (s.pair m i) = flip (s.center m i) := by
  rw [center,pair_eq,Cell.center_mirror]
  rfl

theorem side_iff (m : ℕ) (i : Fin (s.count m)) :
    i ∈ s.side m ↔ s.center m i ∈ half := by simp [side]

theorem transport (m : ℕ) (i : Fin (s.count m)) :
    s.pair m i ∈ s.side m ↔ i ∉ s.side m := by
  simp only [side_iff,center,pair_eq,Cell.mirror_side]

theorem covers (m : ℕ) : (s.side m).image (s.pair m) = (s.side m)ᶜ := by
  ext i
  rw [Finset.mem_compl,Finset.mem_image]
  constructor
  · rintro ⟨j,hj,rfl⟩ h
    exact (s.transport m j).mp h hj
  · exact fun h => ⟨_,(s.transport m i).mpr h,s.square m i⟩

theorem dense (m : ℕ) {p : Space} (hp : ‖p‖ = 1) :
    ∃ i, dist p (s.center m i) < s.fine m := by
  obtain ⟨u,hu⟩ := cover (s.width_pos m) hp
  refine ⟨(number (s.width m)).symm u,?_⟩
  change dist p (Cell.center (number (s.width m) ((number (s.width m)).symm u))) < _
  rw [Equiv.apply_symm_apply]
  have := s.width_pos m
  refine hu.trans_lt ?_
  rw [fine,gap]
  field_simp
  norm_num

end Resolution

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
