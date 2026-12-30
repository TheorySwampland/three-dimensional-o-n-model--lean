module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Window.Lane
import Mathlib.Tactic.Linarith

/-! Bounds for all backward jumps and forward history intervals used at one sample. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

namespace Window

open Filter MeasureTheory Reference Carrier Readout Stage
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Recovery.Layer.Band.Tree (extent)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Real (log sqrt)
open Shape (Physics Request Stock)
open Reflect.Source (Meter Known Evidence History Archive Claim)
open Meet (PositiveScale)
open scoped Topology Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {a b m h r₀ B J k n i : ℕ} {K : Channel (width h) A} {hk : Meet.Mixing.Interior K}
    {L σ C D E c η κ α y u ε U V W : ℝ} {j : ℤ} {β : Group3 →* Equiv.Perm A}
    {l : Filter ℕ} {w : ℕ → ℝ} {x : Test w L} {P : Physics} {s : Request P B y u ε}
    {p q : ℕ → ℤ → Letters A} {f g : ℕ → ℤ → ∀ r, Word A r → ℝ}

def retreat (j : ℤ) (k i : ℕ) := j-((i*(k+1):ℕ):ℤ)

theorem retreat_zero (j : ℤ) (k : ℕ) : retreat j k 0 = j := by simp [retreat]

theorem retreat_next (j : ℤ) (k i : ℕ) : retreat j k (i+1)+(k+1:ℕ) = retreat j k i := by
  unfold retreat
  rw [Nat.succ_mul,Nat.cast_add]
  omega

theorem retreat_le (hi : i ≤ n) (hj : (j.natAbs:ℝ) ≤ U*W)
    (hk : ((k+1:ℕ):ℝ) ≤ V*W) :
    ((retreat j k i).natAbs:ℝ) ≤ (U+n*V)*W := by
  rw [retreat,sub_eq_add_neg]
  refine (Nat.cast_le.mpr (Int.natAbs_add_le _ _)).trans ?_
  rw [Nat.cast_add,Int.natAbs_neg,Int.natAbs_natCast,Nat.cast_mul,add_mul,mul_assoc]
  exact add_le_add hj (mul_le_mul (Nat.cast_le.mpr hi) hk (Nat.cast_nonneg _) (Nat.cast_nonneg _))

omit [Nonempty A] [MeasurableSingletonClass A] in
theorem shrink (h : 0 ≤ 1-log x.2) (hU : U ≤ W) (hn : near p q a W x) :
    near p q a U x :=
  fun j hj => hn j (hj.trans (mul_le_mul_of_nonneg_right hU h))

theorem scaled (hx : 0 < x.2) (hx' : x.2 ≤ 1) (hσ : σ ∈ Set.Ioc (0:ℝ) 1)
    (hC : 0 ≤ C) (hW : C ≤ W) (hk : (k:ℝ) ≤ C*(1-log (scale σ x))) :
    (k:ℝ) ≤ W*(1-log x.2) := by
  have hs := Opening.span hx hx' hσ
  exact hk.trans ((mul_le_mul_of_nonneg_left hs.2 hC).trans
    (mul_le_mul_of_nonneg_right hW (zero_le_one.trans (Trace.log_large hx hx'))))

end Window

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
