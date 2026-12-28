module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Terminal.Vacuum

/-! A single nearly maximal realized angular trial controls a whole
family of trials. No topology on the space of signed windows or the
space of test charges is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Trial

open Heat Set

variable {ν : Collision.State} {u : ℕ → ℕ} {t s B ε : ℝ}
    {Z : Type} {mark : Z → Marking ν t u} {W : Set ℝ}

def Realized (mark : Z → Marking ν t u) (W : Set ℝ) (s B L : ℝ) : Prop :=
  ∃ z, ∃ w ∈ W, Nonempty (Heat.Trial (mark z) s B w L)

theorem bounded {A R : ℝ} (hs : 1 ≤ s) (hB : 0 ≤ B)
    (ha : ∀ z, |(mark z).value| ≤ A) (hr : ∀ w ∈ W, |w| ≤ R) :
    BddAbove (abs '' {L | Realized mark W s B L}) := by
  have hp := zero_lt_one.trans_le hs
  refine ⟨A * (B * (R + s ^ (-(11:ℝ)))) + 1,?_⟩
  rintro _ ⟨L,⟨z,w,hw,⟨trial⟩⟩,rfl⟩
  have hm := (hr w hw)
  have hA := (abs_nonneg _).trans (ha z)
  have hq := (trial.quadratic hs).discriminant
  have hh := hq.trans (mul_le_mul (ha z) (mul_le_mul_of_nonneg_left
    (add_le_add_left hm _) hB) (by positivity) hA)
  nlinarith only [hh,sq_nonneg (|L|-1),sq_abs L,abs_nonneg L]

theorem select [Nonempty Z] (hs : 1 ≤ s) (hB : 0 ≤ B) (hw : W.Nonempty)
    {A R : ℝ} (ha : ∀ z, |(mark z).value| ≤ A) (hr : ∀ w ∈ W, |w| ≤ R)
    (hε : 0 < ε) :
    ∃ L, Realized mark W s B L ∧ ∀ v, Realized mark W s B v → |v| ≤ |L| + ε := by
  let S := abs '' {L | Realized mark W s B L}
  obtain ⟨w,hw'⟩ := hw
  obtain ⟨z⟩ := ‹Nonempty Z›
  have hS : S.Nonempty :=
    ⟨|0|,0,⟨z,w,hw',⟨Terminal.emptyTrial _ s w hB⟩⟩,rfl⟩
  obtain ⟨_,⟨L,hL,rfl⟩,hh⟩ := exists_lt_of_lt_csSup hS (sub_lt_self _ hε)
  refine ⟨L,hL,fun v hv => ?_⟩
  exact (le_csSup (bounded hs hB ha hr) (mem_image_of_mem _ hv)).trans (sub_le_iff_le_add.mp hh.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Trial
