module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Domain.Budget
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Index a larger spatial domain by the same physical negative layer. Only single-layer survey estimates are used at the intervening indices. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Dilate

open Critical Filter Finset Real Reference WordJet TreeJet
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Fold.Lag.Endcap.Domain (budget)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m B c j k : ℕ} {K : Channel (width m) A}
    {l : Filter ℕ} {T : ℕ → ℕ} {U : ℤ → Expansion ℕ A X}

def layer (c : ℕ) (n : ℤ) : ℤ := -((n.natAbs / c : ℕ) : ℤ)

def depth (c : ℕ) (T : ℕ → ℕ) (s : ℕ) := c*T s

theorem at_layer (c j : ℕ) : layer c (-(j:ℤ)) = -((j/c:ℕ):ℤ) := by
  rw [layer,Int.natAbs_neg,Int.natAbs_natCast]

theorem exact_layer (hc : 1 ≤ c) (j : ℕ) : layer c (-((c*j:ℕ):ℤ)) = -(j:ℤ) := by
  rw [at_layer,Nat.mul_div_cancel_left _ hc]

theorem exact_test (hc : 1 ≤ c) (r : ℝ) (k j : ℕ) :
    Arm.test (r/c) k (c*j) = Arm.test r k j := by
  have hc' : (0:ℝ) < c := by exact_mod_cast (show 0 < c from hc)
  unfold Arm.test
  rw [Nat.cast_mul]
  congr 1
  field_simp

theorem higher (hc : 1 ≤ c) :
    Tendsto (fun z : ℕ × ℕ => (z.1,c*z.2)) (late l T) (late l (depth c T)) := by
  refine tendsto_inf.mpr ⟨late_stage.prodMk (tendsto_atTop_mono
    (fun z => Nat.le_mul_of_pos_left _ hc) late_high),tendsto_principal.mpr ?_⟩
  rw [late,eventually_inf_principal]
  exact .of_forall fun z hz => Nat.mul_le_mul_left c hz

theorem lower (hc : 1 ≤ c) :
    Tendsto (fun z : ℕ × ℕ => (z.1,z.2/c)) (late l (depth c T)) (late l T) := by
  refine tendsto_inf.mpr ⟨late_stage.prodMk (tendsto_atTop.mpr ?_),tendsto_principal.mpr ?_⟩
  · intro N
    filter_upwards [late_high.eventually_ge_atTop (N*c)] with z hz
    exact (Nat.le_div_iff_mul_le hc).mpr hz
  rw [late,eventually_inf_principal]
  refine .of_forall fun z hz => ?_
  exact (Nat.div_le_div_right hz).trans_eq (Nat.mul_div_cancel_left _ hc)

structure Level (c j : ℕ) : Prop where
  positive : 1 ≤ c
  large : 2*c ≤ j/c
  upper : j ≤ 2*c*(j/c)

theorem level (hc : 1 ≤ c) : ∀ᶠ j in atTop, Level c j := by
  filter_upwards [eventually_ge_atTop (2*c*c)] with j hj
  have h := (Nat.le_div_iff_mul_le hc).mpr hj
  refine ⟨hc,h,?_⟩
  have ht := (Nat.div_lt_iff_lt_mul hc).mp (Nat.lt_succ_self (j/c))
  rw [Nat.succ_mul,mul_comm (j/c)] at ht
  rw [mul_assoc]
  have hi : c ≤ c*(j/c) := Nat.le_mul_of_pos_right _ (by omega)
  omega

namespace Level

variable (h : Level c j)
include h

theorem scale (B : ℕ) : B*j ≤ budget B (2*c)*(j/c) :=
  (Nat.mul_le_mul_left _ h.upper).trans (Fold.Lag.Endcap.Domain.bound ..)

theorem count (B : ℕ) : j^B ≤ (j/c)^(budget B (2*c)) :=
  (Nat.pow_le_pow_left h.upper _).trans
    (Fold.Lag.Endcap.Domain.count h.large (by have := h.large; have := h.positive; omega) _)

theorem extent (B : ℕ) : exp (B*(j:ℝ)) ≤ exp (budget B (2*c)*(↑(j/c):ℝ)) :=
  exp_le_exp.mpr (by exact_mod_cast h.scale B)

theorem window (B : ℕ) :
    box ⌈exp (B*(j:ℝ))⌉₊ ⊆ box ⌈exp (budget B (2*c)*(↑(j/c):ℝ))⌉₊ :=
  Critical.Cut.box_subset (Nat.ceil_mono (h.extent B))

theorem error (M : ℕ) :
    exp (-(↑(M*(2*c)):ℝ)*(↑(j/c):ℝ)) ≤ exp (-(M:ℝ)*j) := by
  rw [exp_le_exp,neg_mul,neg_mul,neg_le_neg_iff]
  exact_mod_cast (Nat.mul_le_mul_left M h.upper).trans_eq (Nat.mul_assoc ..).symm

end Level

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Dilate
end
