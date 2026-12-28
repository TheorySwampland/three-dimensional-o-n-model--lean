module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Loss.Last
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Choose.Prefix

/-! Compose two first-arrival prefixes without reading the holding
time at either new vertex. The terminal table test can still depend
on every physical radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open MeasureTheory NonGaussian NonGaussian.Bridge Arrival
open scoped ENNReal Classical

namespace Choose

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (G : Bridge.Graph I E)
    {q : I → ℝ} {a b : I}

theorem arrival_measurable (a b : I) (u : List I) {F : (I → ℝ) → ℝ≥0∞} (hf : Measurable F) :
    Measurable fun q => arrival G q a b u (fun h => F (h 0)) := by
  have hm : Measurable (fun h : History I => h 0) := measurable_pi_apply 0
  have hi : Measurable (initial (I := I)) := Measurable.of_eval fun _ => measurable_id
  have he := (hf.comp hm).mul ((continuous_vacuum G).measurable.ennreal_ofReal.comp hm)
  by_cases h : (u ++ [b]).head? = some a
  · simp only [arrival,h,ite_true]
    exact ((measurable_run G _ _ he).comp hi).div (continuous_vacuum G).measurable.ennreal_ofReal
  simp only [arrival,ite_eq_right h]
  exact measurable_const

theorem arrival_join (q : I → ℝ) (a b j : I) (u v : List I) (F : (I → ℝ) → ℝ≥0∞) :
    arrival G q a b (u ++ j :: v) (fun h => F (h 0)) =
      arrival G q a j u (fun h => arrival G (h 0) j b (j :: v) (fun k => F (k 0))) := by
  let R (h : History I) := F (h 0) * ENNReal.ofReal (vacuum G (h 0))
  have hr (h k : History I) (he : h 0 = k 0) : R h = R k := by unfold R; rw [he]
  have hs (h : History I) :
      arrival G (h 0) j b (j :: v) (fun k => F (k 0)) * ENNReal.ofReal (vacuum G (h 0)) =
        run G j (v ++ [b]) R h := by
    rw [arrival,List.cons_append,List.head?_cons,ite_eq_left rfl,List.tail_cons,
      ENNReal.div_mul_cancel (ENNReal.ofReal_pos.mpr (vacuum_pos _ _)).ne' ENNReal.ofReal_ne_top]
    exact run_present G _ _ hr _ h rfl
  conv_rhs => rw [arrival]
  simp only [hs]
  cases u with
  | nil =>
    by_cases h : j = a
    · subst j
      rw [arrival]
      simp only [List.nil_append,List.cons_append,List.head?_cons,List.tail_cons,ite_true,run_nil]
      rfl
    · simp [arrival,h]
  | cons i u =>
    by_cases h : i = a
    · subst i
      have hw : (u ++ j :: v) ++ [b] = (u ++ [j]) ++ (v ++ [b]) := by simp
      have he : finish a (u ++ [j]) = j := by rw [finish_append]; rfl
      rw [arrival]
      simp only [List.cons_append,List.head?_cons,List.tail_cons,ite_true,hw,run_append G a (u ++ [j]),
        he]
      rfl
    · simp [arrival,h]

def stopped (q : I → ℝ) (a b : I) (d : (I → ℝ) → ℝ) (ε : ℝ) (w : List I) : ℝ≥0∞ :=
  if ∀ i ∈ w, i ≠ b then
    arrival G q a b w (fun t => if d (t 0) ≤ ε then ENNReal.ofReal (response G (t 0) b b) else 0)
  else 0

theorem stopped_measurable (a b : I) {d : (I → ℝ) → ℝ} (hd : Measurable d)
    (ε : ℝ) (w : List I) : Measurable fun q => stopped G q a b d ε w := by
  by_cases h : ∀ i ∈ w, i ≠ b
  · simp only [stopped,ite_eq_left h]
    exact arrival_measurable G _ _ _ (F := fun r =>
      if d r ≤ ε then ENNReal.ofReal (response G r b b) else 0)
      (Measurable.ite (measurableSet_le hd measurable_const)
        (continuous_response G _ _).measurable.ennreal_ofReal measurable_const)
  simp only [stopped,ite_eq_right h]
  exact measurable_const

theorem stopped_join (q : I → ℝ) (a b j : I) (d : (I → ℝ) → ℝ) (ε : ℝ)
    {u : List I} (hu : ∀ i ∈ u, i ≠ b) (v : List I) :
    stopped G q a b d ε (u ++ j :: v) =
      arrival G q a j u (fun h => stopped G (h 0) j b d ε (j :: v)) := by
  by_cases h : ∀ i ∈ j :: v, i ≠ b
  · have he : ∀ i ∈ u ++ j :: v, i ≠ b := by
      intro i hi
      exact (List.mem_append.mp hi).elim (hu i) (h i)
    simp only [stopped,ite_eq_left he,ite_eq_left h]
    exact arrival_join G _ _ _ _ _ _ (fun r =>
      if d r ≤ ε then ENNReal.ofReal (response G r b b) else 0)
  · have he : ¬ ∀ i ∈ u ++ j :: v, i ≠ b :=
      fun h' => h fun i hi => h' i (List.mem_append.mpr (.inr hi))
    simp only [stopped,ite_eq_right he,ite_eq_right h]
    simp [arrival]

end Choose
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak
