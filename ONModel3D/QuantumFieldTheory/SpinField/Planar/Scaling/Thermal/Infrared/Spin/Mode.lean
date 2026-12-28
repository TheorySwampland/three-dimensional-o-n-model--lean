module

public import StressTensor.Unitarity.Trace
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.Linarith

/-! The first displacement Gram form bounds every angular frequency.
The argument works on a real inner product space of any dimension. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Spin

open StressTensor.Unitarity StressTensor.Unitarity.Angular
open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A real pair transforming at a single frequency about one axis. -/
structure Mode (A : Angular V) (l : ℝ) (u v : V) : Prop where
  first : A.X u = l • v
  second : A.X v = (-l) • u

variable {A : Angular V} {l p : ℝ} {u v : V}

/-- Positivity excludes a negative eigenvalue of the angular coupling
whose magnitude exceeds the energy bound. -/
theorem zero_row (hp : A.Positive p) (hl : p < l) {w : Row V}
    (hw : A.L w = (-l) • w) : w = 0 := by
  have h := hp w
  rw [hw,pair_smul_right] at h
  exact pair_zero w (nonpos_of_mul_nonpos_right (by linarith only [h]) (sub_pos.mpr hl))

theorem Mode.weak (h : Mode A l u v) (hp : A.Positive p) (hl : p < l) :
    u = 0 ∧ v = 0 := by
  have hh := hp (u,v,0)
  rw [pair_self,pair_L] at hh
  simp only [h.second,map_zero,inner_zero_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,add_zero] at hh
  have hs := A.skewX u v
  rw [h.first,h.second,real_inner_smul_right,real_inner_smul_left,
    real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at hs
  have hz : ‖u‖^2 + ‖v‖^2 ≤ 0 :=
    nonpos_of_mul_nonpos_right (by linarith only [hh,hs]) (sub_pos.mpr hl)
  exact ⟨norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith [sq_nonneg ‖u‖,sq_nonneg ‖v‖])),
    norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith [sq_nonneg ‖u‖,sq_nonneg ‖v‖]))⟩

/-- The two transverse velocities raise the frequency together. -/
theorem Mode.raise (h : Mode A l u v) :
    Mode A (l + 1) (A.Y u - A.Z v) (A.Y v + A.Z u) := by
  have xy (w : V) := sub_eq_iff_eq_add.mp (A.XY w)
  have xz (w : V) : A.X (A.Z w) = A.Z (A.X w) - A.Y w :=
    (eq_sub_iff_add_eq.mpr (by rw [add_comm]; exact (sub_eq_iff_eq_add.mp (A.ZX w)).symm))
  constructor
  · rw [map_sub,xy,xz,h.first,h.second,map_smul,map_smul]
    module
  · rw [map_add,xy,xz,h.first,h.second,map_smul,map_smul]
    module

theorem Mode.casimir (h : Mode A l u v) (hp : A.Positive p) (hl : p < l + 1) :
    A.C u = (l * (l + 1)) • u := by
  obtain ⟨hf,hs⟩ := h.raise.weak hp hl
  have hy := sub_eq_zero.mp hf
  have hz := eq_neg_of_add_eq_zero_right hs
  rw [Angular.C,h.first,map_smul,h.second,hy,hz,map_neg,
    sub_eq_iff_eq_add.mp (A.YZ v),h.second]
  module

/-- This polynomial in the coupling selects the forbidden frequency
on a row whose entries have Casimir value l(l+1). -/
def select (A : Angular V) (l : ℝ) (w : Row V) : Row V :=
  A.L (A.L w) + (1-l) • A.L w - l • w

theorem select_zero (hp : A.Positive p) (hl : p < l + 1) {w : Row V}
    (hc : A.M w = (l * (l+1)) • w) : select A l w = 0 := by
  have hh := A.cubic w
  rw [hc,map_smul] at hh
  apply zero_row hp hl
  rw [select,map_sub,map_add,map_smul,map_smul,
    show A.L (A.L (A.L w)) = (l * (l+1)) • A.L w + (l * (l+1)) • w - A.L w -
      (2:ℝ) • A.L (A.L w) from by rw [← hh,add_sub_cancel_right,add_sub_cancel_right]]
  module

theorem select_trace (A : Angular V) (l : ℝ) (u : V) :
    trace (select A l) u = (2:ℝ) • A.C u - (3*l) • u := by
  simp [trace,select,L_apply,e₀,e₁,e₂,Angular.C]
  module

/-- Sharp spin bound. This also covers the spin-one threshold. -/
theorem Mode.zero (h : Mode A l u v) (hp : A.Positive p)
    (hl : p < l + 1) (hm : 1 ≤ l) : u = 0 ∧ v = 0 := by
  have hc := h.casimir hp hl
  have ht := select_trace A l u
  have h₀ : select A l (e₀ u) = 0 := select_zero hp hl (by simp [M,e₀,hc])
  have h₁ : select A l (e₁ u) = 0 := select_zero hp hl (by simp [M,e₁,hc])
  have h₂ : select A l (e₂ u) = 0 := select_zero hp hl (by simp [M,e₂,hc])
  rw [trace,h₀,h₁,h₂,hc] at ht
  have hz : (l * (2*l-1)) • u = 0 := by
    calc
      _ = (2:ℝ) • ((l * (l+1)) • u) - (3*l) • u := by module
      _ = 0 := by rw [← ht]; simp
  have hpos := zero_lt_one.trans_le hm
  have hu := (smul_eq_zero.mp hz).resolve_left (mul_pos hpos (by linarith)).ne'
  have hv := h.first.symm.trans (by rw [hu,map_zero])
  exact ⟨hu,(smul_eq_zero.mp hv).resolve_left hpos.ne'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Spin
end
