module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Loop.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Orientation.Route

/-! An open trail with the local pairing factorials restored. The
residual list is left to a continuation, so several trails can be
followed consecutively on a single list of numbered bond copies. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Trail

open Bridge Bridge.Orientation Bridge.Loop

variable {I : Type} [DecidableEq I] [Fintype I]
local notation "B" => List (I × I)

def read (a b : I) (F : List I → B → ℝ) (l : B) : ℝ :=
  slots l [a,b] * draw l a b (fun t w => F t w / slots w [])

theorem read_step (a b : I) (F : List I → B → ℝ) (l : B) :
    read a b F l = (leg a b : ℝ) * F [a] l +
      2⁻¹ * depart a l (fun x w => read x b (fun t => F (a::t)) w) := by
  have ht : slots l [a,b] * (2 * leg a b * (F [a] l / slots l [])) =
      (degree a l + 1 + leg a b) * ((leg a b : ℝ) * F [a] l) := by
    by_cases hb : b = a
    · subst b
      have h := slots_positive l []
      rw [slots_stop]
      simp only [leg,ite_true,Int.cast_one]
      field_simp
    · simp [leg,hb]
  apply mul_left_cancel₀ (slots_pos l a b).ne'
  rw [read,mul_left_comm _ (slots l [a,b]),draw_step,mul_add,ht,
    mul_add (degree a l + 1 + leg a b),← mul_assoc (degree a l + 1 + leg a b) 2⁻¹]
  congr 1
  rw [← depart_mul,← depart_mul]
  apply depart_congr_del
  intro x w _ hd
  rw [slots_move hd,read]
  ring

theorem read_add (a b : I) (F G : List I → B → ℝ) (l : B) :
    read a b (fun t w => F t w + G t w) l = read a b F l + read a b G l := by
  simp only [read,add_div,draw_add,mul_add]

theorem read_mul (a b : I) (k : ℝ) (F : List I → B → ℝ) (l : B) :
    read a b (fun t w => k * F t w) l = k * read a b F l := by
  simp only [read,mul_div_assoc,draw_const_mul]
  ring

@[simp] theorem read_zero (a b : I) (l : B) : read a b (fun _ _ => 0) l = 0 := by
  simp only [read,zero_div,draw_zero,mul_zero]

theorem read_sum {J : Type} (a b : I) (S : Finset J) (F : J → List I → B → ℝ) (l : B) :
    read a b (fun t w => ∑ i ∈ S, F i t w) l = ∑ i ∈ S, read a b (F i) l := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert j S hj ih => simp only [Finset.sum_insert hj,read_add,ih]

theorem read_mono {a b : I} {F G : List I → B → ℝ} {l : B}
    (h : ∀ t w, Route l a b t w → F t w ≤ G t w) : read a b F l ≤ read a b G l :=
  mul_le_mul_of_nonneg_left (draw_mono_of_route l a b fun t w ht =>
    div_le_div_of_nonneg_right (h t w ht) (slots_positive w []).le) (slots_positive _ _).le

theorem read_congr {a b : I} {F G : List I → B → ℝ} {l : B}
    (h : ∀ t w, Route l a b t w → F t w = G t w) : read a b F l = read a b G l :=
  le_antisymm (read_mono fun _ _ ht => (h _ _ ht).le)
    (read_mono fun _ _ ht => (h _ _ ht).ge)

theorem read_nonneg {a b : I} {F : List I → B → ℝ} {l : B}
    (h : ∀ t w, Route l a b t w → 0 ≤ F t w) : 0 ≤ read a b F l :=
  (read_zero a b l).symm.trans_le (read_mono h)

/-- Sum over one complete strand, with no restrictions on its vertex sequence. -/
def link (a b : I) (f : B → ℝ) : B → ℝ := read a b (fun _ => f)

theorem link_step (a b : I) (f : B → ℝ) (l : B) :
    link a b f l = (leg a b : ℝ) * f l +
      2⁻¹ * depart a l (fun x w => link x b f w) := read_step a b _ _

theorem link_mono (a b : I) {f g : B → ℝ} (h : f ≤ g) : link a b f ≤ link a b g :=
  fun _ => read_mono fun _ _ _ => h _

theorem link_nonneg (a b : I) {f : B → ℝ} (h : 0 ≤ f) : 0 ≤ link a b f :=
  fun _ => read_nonneg fun _ _ _ => h _

theorem link_vac (a b : I) (l : B) :
    link a b vac l = slots l [a,b] * orient l
      (StatisticalMechanics.PhaseDiagram.XY.evaluation a /
        StatisticalMechanics.PhaseDiagram.XY.evaluation b) := by
  rw [← trail_total,link,read,trail]
  simp only [vac,mul_div_cancel_left₀ _ (slots_positive _ _).ne', mul_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Encounter.Trail
end
