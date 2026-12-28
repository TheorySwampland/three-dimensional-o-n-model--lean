module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Adjacent

/-! Measured increments of a corrected table come from a single adjacent evaluation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move

open Filter Asymptotics Finset Meet Series
open scoped Topology

variable {X E F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {l : Filter ℕ} {a w : ℕ → ℝ} {x : ℕ → X} {p q : Family ℕ X E} {u : Family ℕ X X}

theorem origin_field [CompleteSpace F] {W : E → F} {t : FormalMultilinearSeries ℝ E F}
    {o : E} (ht : HasFPowerSeriesAt W t o)
    (ho : Tendsto (fun n => origin (p n)) l (𝓝 o)) :
    ∀ᶠ n in l, origin (substitute t o (p n)) = W (origin (p n)) := by
  obtain ⟨_,h⟩ := ht
  obtain ⟨C,hC⟩ := ((moving_expansion h ho).2 (fun _ => 0) tendsto_const_nhds 0).bound
  filter_upwards [hC] with n hn
  rw [substitute, origin_comp]
  simp only [zero_add, add_zero, jet_at_zero, norm_zero, pow_one, mul_zero] at hn
  exact (sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hn (norm_nonneg _)))).symm

theorem Adjacent.field [CompleteSpace F] {W : E → F} {t : FormalMultilinearSeries ℝ E F}
    {o : E} (h : Adjacent l w x p) (ht : HasFPowerSeriesAt W t o)
    (hp : BoundedCoeff l p) (ho : Tendsto (fun n => origin (p n)) l (𝓝 o))
    (hw : Tendsto w l (𝓝 0)) (hx : x =O[l] w) :
    Adjacent l w x (fun n => substitute t o (p n)) := by
  have h₁ := h.limit hp hw hx ho
  have h₂ := Agree.analytic h ht.analyticAt
    (Eventually.of_forall fun m => jet_limit hp ho (hx.trans_tendsto hw) m)
    (Eventually.of_forall fun _ => h₁)
  refine (values_field ht hp ho hw (Eventually.of_forall fun _ => hx)).trans
    (h₂.trans (Agree.eq fun _ => ?_))
  exact (origin_field (p := fun n => p (n+1)) ht h₁).mono fun _ he => he.symm

def measure (P : E →L[ℝ] F) (o : E) (p : Family ℕ X E) (n : ℕ) : F :=
  P (origin (p n) - o)

/-- The constant coefficient of the chosen step is exactly the difference of the
measured values, including at visits outside the filter. -/
theorem Adjacent.step [CompleteSpace F] (h : Adjacent l w x p) (P : E →L[ℝ] F) (o : E)
    (hp : BoundedCoeff l p) (hu : BoundedCoeff l u) (hw : PositiveScale l w)
    (hx : x =O[l] w) (he : ∀ᶠ n in l, origin (u n) = x n) :
    ∃ b : Family ℕ X F, BoundedCoeff l b ∧ Secant.Step l w (column P p) u b ∧
      ∀ n, origin (b n) = measure P o p (n+1) - measure P o p n := by
  refine Move.step (column_bound P hp) hu
    (hx.congr' (he.mono fun _ hi => hi.symm) EventuallyEq.rfl) hw he ?_
  intro N
  filter_upwards [h N] with m hm
  refine ((P.isBigO_comp _ _).trans hm).congr_left fun n => ?_
  rw [column_jet, show origin (column P p n) = 0 by simp [column, origin], zero_add]
  simp only [values, measure, map_sub]
  abel

variable {A : Family ℕ X (X →L[ℝ] E)}

/-- The multiplier includes its sign. -/
def adjust (p : Family ℕ X E) (A : Family ℕ X (X →L[ℝ] E)) (u : Family ℕ X X) :
    Family ℕ X E := p + Series.apply A u

theorem adjust_factor (hA : BoundedCoeff l A) (hw : PositiveScale l w) :
    Factor l w (adjust p A u - p) u A := by
  rw [adjust, add_sub_cancel_left, factor_iff_close (hw.pos.mono fun _ h => h.le)]
  exact ⟨hA, Close.refl _⟩

theorem adjust_bounded (hp : BoundedCoeff l p) (hA : BoundedCoeff l A)
    (hu : BoundedCoeff l u) : BoundedCoeff l (adjust p A u) :=
  bounded_add hp (Secant.apply_bounded hA hu)

theorem Adjacent.adjust (h : Adjacent l w x p) (hA : Adjacent l w x A)
    (hu : Adjacent l w x u) (hb : BoundedCoeff l A) (hc : BoundedCoeff l u)
    (hw : Tendsto w l (𝓝 0)) (hx : x =O[l] w) :
    Adjacent l w x (Move.adjust p A u) :=
  h.add (hA.action hu hb hc hw hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move
end
