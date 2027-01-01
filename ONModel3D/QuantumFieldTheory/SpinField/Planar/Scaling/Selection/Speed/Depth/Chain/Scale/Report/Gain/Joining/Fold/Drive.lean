module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Balance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Stronger

/-! The measured derivative contains the full field. Use its
integer-period decomposition to correct that derivative in the
drift ideal, keeping the uncorrected displacement throughout. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold

open Filter Network Finset
open Chart.Phase (along geometric)
open scoped Topology Ring

variable {V G U : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup U] [NormedSpace ℝ U]
    {θ : ℝ} {M : G →L[ℝ] G}

open Asymptotics Meet Selection.Path Selection.Path.Series
open Move Secant

variable {o : V} {L : V →L[ℝ] U} {B : V → G →L[ℝ] G}
    {A D : V → G →L[ℝ] U} {W : V → Corrections G →L[ℝ] G →L[ℝ] V}
    {Ω : Type*} {test : Ω → U →L[ℝ] ℝ}

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace G] [CompleteSpace V] [CompleteSpace U]
    {l : Filter ℕ} {w : ℕ → ℝ} {x : ℕ → X}
    {p : Family ℕ X V} {u : Family ℕ X X} {R : Family ℕ X (X →L[ℝ] G)}
    {K : Family ℕ X (G →L[ℝ] U)}
    {a : FormalMultilinearSeries ℝ V (G →L[ℝ] U)}
    {m : FormalMultilinearSeries ℝ V (G →L[ℝ] G)}

set_option maxHeartbeats 1900000 in
theorem PeriodRows.drive {b : V} {E : V →L[ℝ] V} {q : Family ℕ X V}
    (h : PeriodRows θ b L test (B ∘ E) (A ∘ E) D W)
    (hA : HasFPowerSeriesAt A a o) (hB : HasFPowerSeriesAt B m o) (h₀ : B o = 0)
    (hp : BoundedCoeff l p) (ho : Tendsto (fun n => origin (p n)) l (𝓝 o))
    (hw : PositiveScale l w) (hx : x =O[l] w) (hq : Stronger l w x E b o p q)
    (hu : BoundedCoeff l u) (hR : BoundedCoeff l R)
    (hm : Modulo l w u (R ⋄ (identity ℕ X X + derivative u))
      ((identity ℕ X G + atTable m o p) ⋄ R))
    (hk : Evaluates l w q D K)
    (hr : Modulo l w u (derivative (read L p)) (K ⋄ R)) :
    ∃ c : Family ℕ X (G →L[ℝ] V), BoundedCoeff l c ∧ Move.Adjacent l w x c ∧
      (∀ᶠ n in l, ∀ j, j = n ∨ j = n+1 →
        origin (c j) = corrector θ (B ∘ E) W (origin (q j))) ∧
      Modulo l w u (derivative (read L p) + (fixed X L ⋄ (c ⋄ R)) ⋄ derivative u)
        (atTable a o p ⋄ R) := by
  have hb : AnalyticAt ℝ (B ∘ E) b :=
    hB.analyticAt.comp_of_eq (E.analyticAt b) hq.base
  have hz : (B ∘ E) b = 0 := (congrArg B hq.base).trans h₀
  obtain ⟨c,hc⟩ := corrector_analytic h.small hb hz h.analytic
  have ht := Evaluates.field hc hq.bounded hq.limit hw.zero
  have ha := hq.pull (Evaluates.field hA hp ho hw.zero)
  have hv := hq.pull (Evaluates.field hB hp ho hw.zero)
  have hv' := ((Evaluates.constant L).compose ht hw.zero).compose hv hw.zero
  have he := (hk.add hv').close ha hq.bounded hq.limit hw (h.balance hb hz)
  have hh := Move.correction_term L ht.bounded hu hm
  refine ⟨atTable c b q,ht.bounded,hq.adjacent.field hc hq.bounded hq.limit hw.zero hx,?_,
    (hr.add hh).trans (((add_left _ _ _).symm.modulo u).trans ((he.modulo u).before hR))⟩
  have hn := hq.adjacent.limit hq.bounded hw.zero hx hq.limit
  filter_upwards [origin_field (p := q) hc hq.limit,
    origin_field (p := fun n => q (n+1)) hc hn] with i hi hi'
  rintro j (rfl | rfl)
  · exact hi
  · exact hi'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold
end
