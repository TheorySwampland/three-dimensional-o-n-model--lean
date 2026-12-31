module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Sweep.Rate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A fixed logarithmic interval about the measured center. The
input interval to the sweep is wider than its useful output. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Residual

open Filter Meet
open scoped Classical

variable {l : Filter ℕ} {y : ℕ → ℝ} {B C : ℝ} {T : ℕ} {P : ℕ × ℤ → Prop}

def slice (l : Filter ℕ) (y : ℕ → ℝ) (B : ℝ) : Filter (ℕ × ℤ) :=
  comap Prod.fst l ⊓ principal {s | (s.2.natAbs:ℝ) ≤ B*window y s.1}

theorem on_slice : (∀ᶠ s in slice l y B, P s) ↔
    ∀ᶠ s in l, ∀ i : ℤ, (i.natAbs:ℝ) ≤ B*window y s → P (s,i) := by
  rw [slice,eventually_inf_principal,eventually_comap]
  constructor
  · intro h
    filter_upwards [h] with s hs i hi
    exact hs (s,i) rfl hi
  intro h
  filter_upwards [h] with s hs x hx hi
  subst s
  exact hs x.2 hi

theorem time_limit (l : Filter ℕ) (y : ℕ → ℝ) (B : ℝ) :
    Tendsto Prod.fst (slice l y B) l := tendsto_comap.mono_left inf_le_left

theorem scale_slice (hy : PositiveScale l y) (B : ℝ) :
    PositiveScale (slice l y B) (fun s => y s.1) :=
  ⟨(time_limit _ _ _).eventually hy.pos,hy.zero.comp (time_limit _ _ _)⟩

theorem radius (l : Filter ℕ) (y : ℕ → ℝ) (B : ℝ) :
    ∀ᶠ s in slice l y B, (s.2.natAbs:ℝ) ≤ B*window y s.1 :=
  on_slice.mpr (.of_forall fun _ _ hi => hi)

theorem subinterval (hy : PositiveScale l y) (h : B ≤ C) : slice l y B ≤ slice l y C := by
  refine le_inf (time_limit _ _ _).le_comap ?_
  apply le_principal_iff.mpr
  refine on_slice.mpr ?_
  filter_upwards [hy.large] with s hs i hi
  exact hi.trans (mul_le_mul_of_nonneg_right h (zero_le_one.trans hs))

def after (s : ℕ × ℤ) := (s.1,s.2+1)

theorem next_slice (hy : PositiveScale l y) (B : ℝ) :
    Tendsto after (slice l y B) (slice l y (B+1)) := by
  refine tendsto_inf.mpr ⟨tendsto_comap_iff.mpr (time_limit l y B),tendsto_principal.mpr ?_⟩
  refine on_slice.mpr ?_
  filter_upwards [hy.large] with s hs i hi
  change ((i+1).natAbs:ℝ) ≤ (B+1)*window y s
  rw [add_mul,one_mul]
  refine le_trans ?_ (add_le_add hi hs)
  exact_mod_cast (show (i+1).natAbs ≤ i.natAbs + 1 by omega)

def reach (T : ℕ) : ℝ := 3*((T:ℝ)+1)+1

theorem reach_pos (T : ℕ) : 0 < reach T := by unfold reach; positivity

theorem into (hy : PositiveScale l y) (h : ∀ᶠ s in slice l y (reach T), P s) :
    ∀ᶠ s in l, ∀ i ≤ 3*depth y T s+1, P (s,(i:ℤ)-depth y T s) := by
  filter_upwards [on_slice.mp h,hy.upper_depth T,hy.large] with s hs hu hv i hi
  apply hs
  have he := (Nat.cast_le (α := ℝ)).mpr (show ((i:ℤ)-depth y T s).natAbs ≤
    3*depth y T s+1 by omega)
  push_cast at he
  unfold reach
  linarith only [hu,hv,he]

theorem out (hy : PositiveScale l y) (hT : 2*B ≤ T)
    (h : ∀ᶠ s in l, ∀ i : ℕ, 2*i ≤ 3*depth y T s → P (s,(i:ℤ)-depth y T s)) :
    ∀ᶠ s in slice l y B, P s := by
  refine on_slice.mpr ?_
  filter_upwards [h,hy.large] with s hs hv i hi
  have hu : 2*(i.natAbs:ℝ) ≤ (depth y T s:ℝ) := by
    have h₀ := (mul_le_mul_of_nonneg_right hT (zero_le_one.trans hv)).trans (lower_depth y T s)
    linarith only [h₀,hi]
  have hu' : 2*i.natAbs ≤ depth y T s := by exact_mod_cast hu
  let j := ((depth y T s:ℤ)+i).toNat
  have he : (j:ℤ)-depth y T s = i := by unfold j; omega
  simpa only [he] using hs j (by unfold j; omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Residual
end
