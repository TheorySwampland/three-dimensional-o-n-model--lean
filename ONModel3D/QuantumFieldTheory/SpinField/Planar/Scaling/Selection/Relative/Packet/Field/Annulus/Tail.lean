module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Early
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Late
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Annulus.Coordinates
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Polynomial dependence on the original support and geometric
decay at one rate common to every moment order, on the kernel
measured by the actual radial reading of local letters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Model

open Critical MeasureTheory Reference Meet.Reading
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Band.Tree (extent width_extent)
open Annulus (High Gap ratio ratio_pos ratio_lt volume volume_eq coordinates)
open Meet.Restart.Layer (advance)
open LocalTest (regular)

variable {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ} {A : Type}
    [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    (v : Model Q Δ m A)

def remainder : Set (regular v.fixed) :=
  {F | F ∈ v.U.Sym v.fixed ∧
    ∀ (n : ℕ) (f : (↥(box n) → A) → ℝ),
      F.val = (Hilbert.tests v.q).expand (box n) f → High v.system (v.cylinder f)}

theorem geometric :
    ∃ (a : ℕ) (R : ℝ), 0 < R ∧ R < 1 ∧
      ∀ p : ℕ, 2 ≤ p → ∃ C ≥ (0:ℝ), ∀ t n : ℕ, ∀ F ∈ v.remainder, Localized n F →
        lpNorm ((v.power t) F).val p v.q.toMeasure ≤
          C * R^t * (Meet.Reading.Orbit.weight a n * lpNorm F.val p v.q.toMeasure) := by
  obtain ⟨α,hg⟩ := Annulus.gap v.system
  obtain ⟨R,hR,hR'⟩ := exists_between
    (max_lt (by norm_num : (3/4:ℝ) < 1) (ratio_lt v.wide hg.1))
  have hR₀ : 0 < R := (ratio_pos m α).trans (max_lt_iff.mp hR).2
  obtain ⟨a,B,hB,hk⟩ := coordinates v.wide (half_pos v.radius.property) hR₀ hR'
  refine ⟨a,R,hR₀,hR',fun p hp => ?_⟩
  obtain ⟨C,hC,hl⟩ := v.late hp hg hR
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  refine ⟨C*B,mul_nonneg hC₀ hB,fun t n F hF hf => ?_⟩
  let X := lpNorm F.val p v.q.toMeasure
  have hX : 0 ≤ X := lpNorm_nonneg
  obtain ⟨k,hk₀,hs,hv⟩ := hk n
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk₀.ne'
  rw [Nat.succ_eq_add_one,← volume_eq] at hv
  have hw : 2*((n:ℝ)+1)/(width (extent m j):ℝ) < v.radius.val/2 := by
    rw [width_extent,Nat.cast_pow]
    exact hs
  have hv' : volume m j * X ≤ B * R^(j+1) * ((n:ℝ)+1)^a * X :=
    mul_le_mul_of_nonneg_right hv hX
  rw [Meet.Reading.Orbit.weight]
  rcases le_total (j+1) t with ht|ht
  · obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le ht
    obtain ⟨f,hf⟩ := v.representative F hf
    refine (hl j n ⟨F,hF.1⟩ f hf (hF.2 n f hf) hw l).trans ?_
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv'
      (pow_nonneg hR₀.le l)) hC₀).trans_eq ?_
    rw [pow_add]
    unfold X
    ring
  have h₁ : 1 ≤ (width m:ℝ) := one_le_two.trans v.wide.le
  refine (v.early F (by omega : 1 ≤ p) t).trans ?_
  have h₂ : ((width m:ℝ)^t)^3 ≤ volume m j := by
    rw [volume_eq]
    exact pow_le_pow_left₀ (by positivity) (pow_le_pow_right₀ h₁ ht) _
  have h₃ : R^(j+1) ≤ R^t := pow_le_pow_of_le_one hR₀.le hR'.le ht
  refine ((mul_le_mul_of_nonneg_right h₂ hX).trans hv').trans ?_
  refine le_trans ?_ (le_of_eq (show C * (B*R^t*((n:ℝ)+1)^a*X) =
    C*B * R^t * (((n:ℝ)+1)^a*X) by ring))
  refine le_trans ?_ (le_mul_of_one_le_left (by positivity) hC)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h₃ hB) (by positivity)) hX

theorem decays {S : Set (regular v.fixed)} (h : S ⊆ v.remainder) :
    Decays (advance v.homogeneous v.estimates) S := by
  obtain ⟨a,R,hR,hR',hu⟩ := v.geometric
  intro p hp
  obtain ⟨C,hC,hB⟩ := hu p hp
  exact ⟨a,C,R,hC,hR,hR',fun t n F hf => hB t n F (h hf)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Model
end
