module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Positive.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Relay.Location
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! All the distance and calibration thresholds on the path are
polynomial. The upper extent is measured once in the child grid. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Positive

open Critical Reference Filter Finset
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open QFTInfra.Foundation (Point radius)
open Restore.Terminal (parent)
open scoped Classical Topology

variable {m N j n : ℕ} {r τ ρ : Spacing} {p : Site}
local notation "b" => (width m:ℝ)

def inner (ρ : Spacing) : Spacing := ⟨ρ.val/64,div_pos ρ.property (by norm_num)⟩

theorem inner_le (ρ : Spacing) : 16*(inner ρ).val ≤ ρ.val := by
  unfold inner
  dsimp only
  linarith only [show 0 < ρ.val from ρ.property]

theorem separated (ρ τ r : Spacing) :
    16*Layout.diameter (inner ρ) τ r ≤ Layout.diameter ρ τ r := by
  apply Nat.le_floor
  rw [Nat.cast_mul,Nat.cast_ofNat]
  refine (mul_le_mul_of_nonneg_left (Nat.floor_le
    (mul_nonneg (inner ρ).property.le (Nat.cast_nonneg (Layout.height τ r)))) (by norm_num : (0:ℝ) ≤ 16)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (inner_le _) (Nat.cast_nonneg _)

theorem wide (N C : ℕ) (τ : Spacing) :
    ∀ᶠ j : ℕ in atTop, ∀ r : Spacing, (j:ℝ)^(4*N+8) ≤ r.val → C*j^4 ≤ Layout.height τ r := by
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (C/τ.val)] with j hj ht r hr
  apply Nat.le_floor
  rw [Nat.cast_mul,Nat.cast_pow]
  have hh := mul_le_mul_of_nonneg_right ((div_le_iff₀ τ.property).mp ht)
    (pow_nonneg (Nat.cast_nonneg (α := ℝ) j) 4)
  refine hh.trans ?_
  rw [mul_comm (j:ℝ) τ.val,mul_assoc,← pow_succ']
  exact mul_le_mul_of_nonneg_left
    ((pow_le_pow_right₀ (Nat.one_le_cast.mpr hj) (by omega : 5 ≤ 4*N+8)).trans hr) τ.property.le

theorem wide_parent (N C m : ℕ) (τ : Spacing) :
    ∀ᶠ j : ℕ in atTop, ∀ r : Spacing, (j:ℝ)^(4*N+8) ≤ r.val →
      C*j^4 ≤ Layout.height τ (parent m r) := by
  filter_upwards [wide N C (parent m τ)] with j hj r hr
  rw [Layout.height,parent]
  simpa only [Layout.height,parent,div_mul_eq_mul_div,mul_div_assoc] using hj r hr

theorem wide_ring (N C : ℕ) (τ ρ : Spacing) :
    ∀ᶠ j : ℕ in atTop, ∀ r : Spacing, (j:ℝ)^(4*N+8) ≤ r.val →
      C*j^4 ≤ Layout.diameter ρ τ r := by
  obtain ⟨d,hd⟩ := exists_nat_ge (C/ρ.val)
  filter_upwards [wide N d τ] with j hj r hr
  apply Nat.le_floor
  rw [Nat.cast_mul,Nat.cast_pow]
  refine (mul_le_mul_of_nonneg_right ((div_le_iff₀ ρ.property).mp hd) (by positivity :
    0 ≤ (j:ℝ)^4)).trans ?_
  rw [mul_comm (d:ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hj r hr) ρ.property.le

theorem space (hp : ‖p‖ ≤ b) (hτ : τ.val ≤ 1) (hr : r.val ≤ b^j)
    {x : Point 2} (hx : radius x ≤ 4) :
    ‖Layout.point p r x‖ + (Layout.height τ r:ℝ) + 2*b ≤
      (TreeJet.Layout.smallBox m j:ℝ) := by
  have hb : 1 ≤ b := Nat.one_le_cast.mpr (width_pos m)
  have ht : 1 ≤ b^j := one_le_pow₀ hb
  have h₀ := (norm_le_norm_sub_add (Layout.point p r x) p).trans
    (add_le_add (Layout.point_upper p r x) hp)
  have hh := (Layout.height_le τ r).trans (mul_le_of_le_one_left r.property.le hτ)
  have hn : ‖x‖ ≤ 4 := (Collision.norm_le_radius _).trans hx
  rw [TreeJet.Layout.smallBox,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
  linarith only [h₀,hh,hr,hb,ht,mul_le_mul_of_nonneg_left hn r.property.le,
    le_mul_of_one_le_left (Nat.cast_nonneg (α := ℝ) (width m)) ht,
    le_mul_of_one_le_left (by positivity : 0 ≤ b^j) hb]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Positive
end
