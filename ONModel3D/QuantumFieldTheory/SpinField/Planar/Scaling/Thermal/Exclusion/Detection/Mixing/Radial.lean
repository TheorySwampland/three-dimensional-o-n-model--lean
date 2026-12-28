module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Expansion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Short
import Mathlib.Order.Filter.Ultrafilter.Basic

/-! From the radial representation of all positive subreadings of a
single charge to the uniform one-mirror estimate for inspections. The
first radius where the expansion applies is a fixed dyadic multiple
of the support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing

open Filter MeasureTheory Selection.Threshold
open Wall (Observable Pair)
open scoped Topology

variable {P : Fiber} {χ : P.Charge} {α : ℝ}
variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {Q : ι → Pair} {X : ι → Observable}
  {J : ℕ} {A C : ℝ}

/-- The microscopic source alone specifies this input. The norm of
the radial state has the physical homogeneity of the ground energy.
Both the coefficient of the primary and the state can depend on the
array, but the first doubling and norm constant are fixed. -/
def Radial (P : Fiber) (χ : P.Charge) (l : Filter ι) (N : ι → ℕ)
    (X : ι → Observable) (J : ℕ) (C : ℝ) : Prop :=
  ∀ (q : ℕ → ℕ) (s : ℝ), 0 < s → Tendsto (fun n => (q n : ℝ) / n) atTop (𝓝 s) →
    ∀ W : ι → Observable, (∀ i, Portion (X i) (2*q (N i)) (W i)) →
      Expansion P χ l X W (fun i => 2*q (N i)) J (C / s^(P.bottom χ))

theorem factor_mono : Monotone factor := fun _ _ h =>
  mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h) (by norm_num)

private theorem normalize (J : ℕ) (α B d : ℝ) {s : ℝ} (hs : 0 < s) :
    (2 * factor J)^α * B * (8:ℝ)^d / (8*s)^d =
      (2 * factor J)^α * (B / s^d) := by
  rw [Real.mul_rpow (by norm_num) hs.le]
  field_simp

theorem Radial.mono (hr : Radial P χ l N X J C) {m : Filter ι} (hm : m ≤ l) :
    Radial P χ m N X J C := by
  intro q s hs hq W hw
  obtain ⟨x,a,hax,hx,hk⟩ := hr q s hs hq W hw
  refine ⟨x,a,hax,hx,fun k => ?_⟩
  obtain ⟨T,hT,hc⟩ := hk k
  exact ⟨T,hT,fun c => (hc c).mono_left hm⟩

/-- Different refinements may give different limiting radial states.
All constants and radii in the conclusion concern the original filter. -/
theorem decay_of_ultra
    (hr : ∀ u : Ultrafilter ι, (u : Filter ι) ≤ l →
      Radial P χ (u : Filter ι) N (fun i => (Q i).X) J C)
    (ht : Current.BoundedTwist) (ha : SourceBounds l N Q (P.bottom χ) A)
    (hn : Tendsto N l atTop) (hd : 0 ≤ P.bottom χ) (hs : SimpleBottom P χ) :
    ∃ α C' : ℝ, P.bottom χ < α ∧ α ≤ P.bottom χ + 1 ∧ 0 < C' ∧
      Decay l N Q α (P.bottom χ) C' := by
  obtain ⟨α,hg⟩ := exists_gap P χ
  obtain ⟨B,hB,hshort⟩ := short ht ha hn
  let M := max B (C+1)
  have hM : 0 < M := hB.trans_le (le_max_left ..)
  have hJ := factor_pos J
  have hα := hd.trans hg.strict.le
  refine ⟨α,(2 * factor J)^α * M * (8:ℝ)^(P.bottom χ),hg.strict,hg.width,
    by positivity,?_⟩
  have hd' (u : Ultrafilter ι) (hl : (u : Filter ι) ≤ l) :
      Decay (u : Filter ι) N Q α (P.bottom χ)
        ((2 * factor J)^α * M * (8:ℝ)^(P.bottom χ)) := by
    have ha' : SourceBounds (u : Filter ι) N Q (P.bottom χ) A :=
      ⟨ha.positive,fun q s h hq => (ha.test q s h hq).filter_mono hl⟩
    refine decay_of_array ha' (hn.mono_left hl) hα ?_
    intro q s hpos hq
    rw [normalize _ _ _ _ hpos]
    intro W hw
    have hV : C / s^(P.bottom χ) < M / s^(P.bottom χ) :=
      div_lt_div_of_pos_right ((lt_add_one C).trans_le (le_max_right ..)) (by positivity)
    obtain ⟨c,hc,hk⟩ := (hr u hl q s hpos hq W hw).long hs hg hw hV
    refine ⟨fun _ => c,.of_forall fun _ => hc,?_⟩
    intro k
    rcases le_total J k with h | h
    · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le h
      exact hk n
    · filter_upwards [(hshort q s hpos hq).filter_mono hl] with i hi
      have hh := factor_pos k
      have hu := (hi _ (hw i) c hc k).trans
        (div_le_div_of_nonneg_right (le_max_left B (C+1)) (by positivity))
      exact mul_le_mul (Real.rpow_le_rpow (by positivity)
        (mul_le_mul_of_nonneg_left (factor_mono h) (by norm_num)) hα) hu
        (Stress.Fixed.Shell.mirror_nonneg ..) (by positivity)
  intro q s hpos hq K hK
  exact Filter.mem_iff_ultrafilter.mpr fun u hu => hd' u hu q s hpos hq K hK

theorem Radial.decay (hr : Radial P χ l N (fun i => (Q i).X) J C)
    (ht : Current.BoundedTwist) (ha : SourceBounds l N Q (P.bottom χ) A)
    (hn : Tendsto N l atTop) (hd : 0 ≤ P.bottom χ) (hs : SimpleBottom P χ) :
    ∃ α C' : ℝ, P.bottom χ < α ∧ α ≤ P.bottom χ + 1 ∧ 0 < C' ∧
      Decay l N Q α (P.bottom χ) C' :=
  decay_of_ultra (fun _ hu => hr.mono hu) ht ha hn hd hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing
