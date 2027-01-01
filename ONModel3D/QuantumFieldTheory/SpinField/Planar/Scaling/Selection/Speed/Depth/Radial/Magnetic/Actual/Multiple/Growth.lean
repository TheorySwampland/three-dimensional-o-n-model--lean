module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Multiple.Limit
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Exponential factors can be paid before the spatial
localization error, which is superexponentially small. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Multiple

open Filter Real Asymptotics
open Recovery.Layer.Band.Tree (combine)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Actual.Update.Ring (span)
open Offset (gain gain_pos gain_one gain_mono gain_add gain_pow gain_later gain_constant quadratic)
open scoped Topology Classical

variable {m d n M N B H J L h r a : ℕ} {c C δ ε : ℝ}

def Bound (f : ℕ → ℝ) := ∃ C : ℝ, ∀ᶠ s in atTop, 0 ≤ f s ∧ f s ≤ gain C s

namespace Bound

variable {f g : ℕ → ℝ}

theorem const (hC : 0 ≤ C) : Bound (fun _ => C) :=
  ⟨1,(gain_constant C one_pos).mono fun _ h => ⟨hC,h⟩⟩

theorem rate (c : ℝ) : Bound (gain c) := ⟨c,.of_forall fun _ => ⟨(Offset.gain_pos ..).le,le_rfl⟩⟩

theorem time : Bound (fun s => (s:ℝ)) := by
  refine ⟨1,.of_forall fun s => ⟨Nat.cast_nonneg _,?_⟩⟩
  rw [gain,one_mul]
  linarith only [add_one_le_exp (s:ℝ)]

theorem radius (B : ℕ) : Bound (fun s => (limit B s:ℝ)) :=
  ⟨B,.of_forall fun _ => ⟨Nat.cast_nonneg _,limit_le ..⟩⟩

theorem add (h : Bound f) (k : Bound g) : Bound (fun s => f s+g s) := by
  obtain ⟨c,h⟩ := h
  obtain ⟨d,k⟩ := k
  refine ⟨max c d+1,?_⟩
  filter_upwards [h,k,gain_later 2 (lt_add_one (max c d))] with s hf hg hs
  exact ⟨add_nonneg hf.1 hg.1,(add_le_add hf.2 hg.2).trans ((Offset.gain_sum ..).trans hs)⟩

theorem mul (h : Bound f) (k : Bound g) : Bound (fun s => f s*g s) := by
  obtain ⟨c,h⟩ := h
  obtain ⟨d,k⟩ := k
  refine ⟨c+d,?_⟩
  filter_upwards [h,k] with s hf hg
  rw [gain_add]
  exact ⟨mul_nonneg hf.1 hg.1,mul_le_mul hf.2 hg.2 hg.1 (Offset.gain_pos ..).le⟩

theorem pow (h : Bound f) (d : ℕ) : Bound (fun s => f s^d) := by
  obtain ⟨c,h⟩ := h
  refine ⟨d*c,?_⟩
  filter_upwards [h] with s hf
  exact ⟨pow_nonneg hf.1 _,(pow_le_pow_left₀ hf.1 hf.2 d).trans_eq (gain_pow ..)⟩

theorem pay (h : Bound f) (hc : 0 < c) (ε : ℝ) :
    ∀ᶠ s in atTop, ∀ n : ℕ, s^2 ≤ n → f s*exp (-(c*n)) ≤ gain ε s := by
  obtain ⟨C,h⟩ := h
  filter_upwards [h,quadratic hc C ε] with s hs ht n hn
  exact (mul_le_mul_of_nonneg_right hs.2 (exp_pos _).le).trans (ht n hn)

theorem discount (h : Bound f) (ε : ℝ) :
    ∃ δ : ℝ, ∀ᶠ s in atTop, f s*gain δ s ≤ gain ε s := by
  obtain ⟨C,h⟩ := h
  refine ⟨ε-C,?_⟩
  filter_upwards [h] with s hs
  exact (mul_le_mul_of_nonneg_right hs.2 (Offset.gain_pos ..).le).trans_eq
    (by rw [← gain_add,add_comm C,sub_add_cancel])

theorem size (m d B : ℕ) :
    Bound (fun s => ((2*Translate.size m d (limit B s) (limit B s):ℕ):ℝ)) := by
  simp only [Translate.size,combine,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat]
  exact (const (by norm_num)).mul ((const (Nat.cast_nonneg _)).mul
    ((((const (by norm_num)).mul (radius B)).add (((radius B).mul (const (Nat.cast_nonneg _))).add
      (const (Nat.cast_nonneg _)))).add (radius B)))

end Bound

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Multiple
end
