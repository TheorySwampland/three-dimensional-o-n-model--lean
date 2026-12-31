module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Absorb
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Impulse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Response

/-! Low coordinates for the perturbed ladder system. The state used to
measure the response stays fixed at the unperturbed radial model. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High

open Network Network.Flow Network.Flow.Slot Filter
open scoped Topology

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {F : Frame κ} {u γ a : ℝ} {η : Wide} (h : Room F u η γ) (p : Placement F u)
    {H U : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup U] [NormedSpace ℝ U]

local notation "E" => Mass F u
local notation "V" => (κ → ℝ)

def query (π : H →L[ℝ] U) (T : H →L[ℝ] H) (f : V →L[ℝ] H) (g : H →L[ℝ] V)
    (D : Block κ) (a : ℝ) (v : ListTable κ) (r : E →L[ℝ] V) : E →L[ℝ] U :=
  -π.comp ((BoundedContinuousFunction.evalCLM ℝ (0:ℤ)).comp
    ((state T f g D).comp (relay h a v r)))

variable {t P : H →L[ℝ] H} {f : (κ → ℝ) →L[ℝ] H} {g : H →L[ℝ] κ → ℝ}
    {D : Block κ} {L α β : ℝ}

omit [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem column_series (r : E →L[ℝ] V) (A : ℕ → Block κ)
    (hA : ∀ n, r.comp ((a • h.advance n).comp (p.column η)) = (a*γ)^(n+1) • A n) :
    series (a*γ) A = (Line.move 0 r).comp ((a • h.positive).comp
      (Line.move 0 (p.column η))) := by
  let J : (Line E →L[ℝ] Line E) →L[ℝ] Transfer κ :=
    (ContinuousLinearMap.compL ℝ (Line V) (Line E) (Line V) (Line.move 0 r)).comp
      ((ContinuousLinearMap.compL ℝ (Line V) (Line E) (Line E)).flip
        (Line.move 0 (p.column η)))
  have hs := J.hasSum (positive_sum h a)
  have he : series (a*γ) A = J (a • h.positive) := by
    refine HasSum.tsum_eq (hs.congr_fun fun j => ?_)
    change _ = (Line.move 0 r).comp ((Line.move ((j:ℤ)+1) (a • h.advance j)).comp
      (Line.move 0 (p.column η)))
    rw [Line.move_comp,Line.move_comp,add_zero,zero_add,hA]
  exact he

omit [MeasurableSpace κ] [DiscreteMeasurableSpace κ] in
theorem column_source (r : E →L[ℝ] V) (A : ℕ → Block κ)
    (hA : ∀ n, r.comp ((a • h.advance n).comp (p.column η)) = (a*γ)^(n+1) • A n)
    (b : V) :
    Line.move 0 r ((a • h.positive) (Line.atom (p.column η b))) =
      series (a*γ) A (Line.atom b) := by
  have he := column_series h p r A hA
  have hu : Line.atom (p.column η b) = Line.move 0 (p.column η) (Line.atom b) := by
    apply BoundedContinuousFunction.ext
    intro n
    rw [Line.move_apply,sub_zero,Line.atom_apply,Line.atom_apply]
    split
    · rfl
    exact (map_zero _).symm
  rw [he,hu]
  rfl

variable (hc : Flow.Control t f g D L) (ha : 0 < a) (hl : a*γ ≤ L)
    (s : Split ((a*γ) • t) P α β) (v₀ : ListTable κ)
    (he : denominator F γ v₀ = base t f g D (a*γ))

include hc ha hl s he

theorem query_column (π : H →L[ℝ] U) (i : U →L[ℝ] H) (hi : Function.Injective i)
    (hp : ∀ x, i (π x) = P x)
    (r : E →L[ℝ] V) (hu : IsUnit (denominator F γ v₀))
    (hA : ∀ n, r.comp ((a • h.advance n).comp (p.column η)) =
      (a*γ)^(n+1) • marked t f g D n) :
    (query h π ((a*γ) • t) f g D a v₀ r).comp (p.column η) = π.comp f := by
  apply ContinuousLinearMap.ext
  intro b
  apply hi
  change i (-π _) = i (π (f b))
  rw [map_neg,hp,hp]
  refine impulse hc (mul_pos ha h.radius).le hl s _ _ ?_
  rw [← he]
  exact (relay_equation h v₀ r a hu (p.column η b)).trans (column_source h p r _ hA b)

theorem query_past (π : H →L[ℝ] U) (hp : ∀ x, π x = 0 → P x = 0) :
    ∀ᶠ v in 𝓝 v₀, IsUnit (denominator F γ v) → ∀ (r : E →L[ℝ] V) (x : E),
      query h π ((a*γ) • t) f g D a v r x = 0 →
      ∀ n ≤ (0:ℤ), relay h a v r x n = 0 := by
  filter_upwards [stable hc (mul_pos ha h.radius).le hl s h.radius.le h.small v₀ he] with v hv
  intro hu r x hx
  exact hv _ (relay_past h v r a hu x) (hp _ (neg_eq_zero.mp hx))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High
end
