module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Ring.Price
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Choose enough parent steps to recenter a displaced test.
Each step removes one binary digit of the translation bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset

open Filter Real Asymptotics
open Recovery.Layer.Band.Tree (combine)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Actual.Update.Ring (span)
open scoped Topology Classical

variable {m d n M N B H L t a : ℕ} {c C δ ε : ℝ}

def spread (B L : ℕ) := 2^(B*L)
def room (B L : ℕ) := (1+L)^B
def gain (δ : ℝ) (L : ℕ) := exp (δ*L)
def depth (m L : ℕ) := m+34+L^2
def after (m d n L : ℕ) := span d*(n+m)+depth m L

theorem gain_pos (δ : ℝ) (L : ℕ) : 0 < gain δ L := exp_pos _
theorem gain_one (hδ : 0 ≤ δ) (L : ℕ) : 1 ≤ gain δ L :=
  one_le_exp_iff.mpr (mul_nonneg hδ (Nat.cast_nonneg _))
theorem gain_add (δ ε : ℝ) (L : ℕ) : gain (δ+ε) L = gain δ L * gain ε L := by
  rw [gain,add_mul,exp_add]; rfl
theorem gain_pow (δ : ℝ) (n L : ℕ) : gain δ L^n = gain (n*δ) L := by
  rw [gain,gain,← exp_natCast_mul,mul_assoc]
theorem gain_mono (h : δ ≤ ε) (L : ℕ) : gain δ L ≤ gain ε L :=
  exp_le_exp.mpr (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _))
theorem spread_mono (h : B ≤ H) (L : ℕ) : spread B L ≤ spread H L :=
  Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right L h)
theorem room_mono (h : B ≤ H) (L : ℕ) : room B L ≤ room H L :=
  Nat.pow_le_pow_right (by omega) h

theorem spread_cast (B L : ℕ) : (spread B L:ℝ) = gain (B*log 2) L := by
  rw [gain,show B*log 2*L = ((B*L:ℕ):ℝ)*log 2 by push_cast; ring,
    exp_natCast_mul,exp_log (by norm_num : (0:ℝ)<2)]
  simp [spread]

theorem parent {v : Site} (hm : 0 < m) (h : v ∈ box (2^(t+1))) :
    ∃ u r : Site, u ∈ box (2^t) ∧ r ∈ box m ∧ v = width m • u+r := by
  have h₂ : 2 ≤ width m := by unfold width; omega
  have hv : v ∈ box (combine (2^t) m) := by
    refine Critical.Cut.box_subset ?_ h
    rw [pow_succ,combine]
    exact (Nat.mul_le_mul_left _ h₂).trans (Nat.le_add_right _ _)
  obtain ⟨⟨u,r⟩,he⟩ := (Recovery.Layer.Band.Tree.grid (2^t) m).surjective ⟨v,hv⟩
  exact ⟨u.val,r.val,u.property,r.property,(congrArg Subtype.val he).symm⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Offset
end
