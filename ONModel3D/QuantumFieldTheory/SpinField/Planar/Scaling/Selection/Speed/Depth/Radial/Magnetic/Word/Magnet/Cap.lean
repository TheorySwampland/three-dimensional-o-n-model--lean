module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Magnet.Power

/-! The diameter of the common input box bounds every inverse pair normalization by one exponential in depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Magnet

open Critical Reference Filter Real
open Survey (Index extentBox axis span shell thickness core)
open Contact (Parcel)
open Magnetic.Word.Cross (gap)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Layer.Band.Tree (combine extent)
open scoped Classical Topology

variable {A : Type} [Fintype A] {m g H j D N L k : ℕ}
    {K : Channel (width m) A} {w : List Signal.Mark} {q : Spacing}
local notation "H₀" => thickness 4 j
local notation "B₀" => extentBox m j

theorem upper (m : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    ∀ᶠ j : ℕ in atTop, ∀ {L N : ℕ}, 1 ≤ L → N ≤ extentBox m j * width L →
      B*((N:ℝ)/L) ≤ exp ((1+log (width m)) * j) := by
  have hm : 0 < (width m:ℝ) := Nat.cast_pos.mpr (width_pos m)
  have hh := tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hh.eventually_ge_atTop (B*(1+11*(width m:ℝ))*3)] with j hj L N hL hN
  change B*(1+11*(width m:ℝ))*3 ≤ exp j at hj
  have hl : 0 < (L:ℝ) := Nat.cast_pos.mpr hL
  have ht : (width L:ℝ) ≤ 3*L := by exact_mod_cast (by unfold width; omega : width L ≤ 3*L)
  have hp : (N:ℝ) ≤ (1+11*(width m:ℝ)) * (width m:ℝ)^j * (width L:ℝ) := by
    exact_mod_cast hN
  rw [add_mul,one_mul,exp_add,mul_comm (log _),exp_natCast_mul,exp_log hm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hj (by positivity))
  rw [← mul_div_assoc,div_le_iff₀ hl]
  exact (mul_le_mul_of_nonneg_left (hp.trans (mul_le_mul_of_nonneg_left ht
    (by positivity))) hB).trans_eq (by ring)

theorem ample (L d : ℕ) (ht : (d:ℝ) ≤ exp (log (width m)/4*j))
    (hu : 20 ≤ exp (log (width m)/4*j))
    (hn : exp (log (width m)/4*j) * exp (log (width m)/4*j) * width L ≤ (N:ℝ)) :
    d*L ≤ N ∧ 2*(10*width L) ≤ N := by
  let t := exp (log (width m)/4*j)
  have h₁ : t ≤ t*t := le_mul_of_one_le_right (by unfold t; positivity)
    ((by norm_num : (1:ℝ) ≤ 20).trans hu)
  have hl : (L:ℝ) ≤ width L := by exact_mod_cast (by unfold width; omega : L ≤ width L)
  have hp : (d:ℝ)*L ≤ (N:ℝ) := (mul_le_mul (ht.trans h₁) hl (Nat.cast_nonneg L)
    (by unfold t; positivity)).trans hn
  have hq : 20*(width L:ℝ) ≤ (N:ℝ) :=
    (mul_le_mul_of_nonneg_right (hu.trans h₁) (Nat.cast_nonneg _)).trans hn
  exact ⟨by exact_mod_cast hp,by rw [← mul_assoc]; exact_mod_cast hq⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Magnet
end
