module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Direct
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Datum

/-! Moving the marked arms to the unit sphere only requires equality
of their individual diagram readings in the stationary quotient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density

open Letter.Period Letter.Period.Magnetic.Germ
open Mark (Trace datum datum_analytic)

variable {κ τ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype τ] [MeasurableSpace τ] [DiscreteMeasurableSpace τ]
    {F : Frame κ} {N : Tuning κ} {r : ℕ} {o : F.Tables} {V : Family → ℝ}
    (s : F.Solvable τ N r o V) (u : Wide) (x : (Fin r → ℝ) → Table.Map F.Tone)

def mixed (n : ℕ) (j : Fin r) (w : Fin F.ends.count → Family) (z : Fin r → ℝ) :=
  ∑ i, (F.ratio.val^3)^(n+1) * datum o u x (w i) z *
    scalar o u x (F.charge s.column rfl) (i,j) z

variable {u x} (hx : AnalyticAt ℝ x 0) (h₀ : x 0 = F.slice o u.width)
    (Z : Fin r → MvPowerSeries (Fin r) ℝ) (M : ℕ)

include hx h₀ in
theorem mixed_analytic (n : ℕ) (j : Fin r) (w : Fin F.ends.count → Family) :
    AnalyticAt ℝ (mixed s u x n j w) 0 :=
  Finset.analyticAt_fun_sum _ fun i _ =>
    (analyticAt_const.mul (datum_analytic o u hx (w i))).mul
      (analytic o u hx h₀ (F.charge s.column rfl) (i,j))

local notation "tr" => Trace.jet Z M

include hx h₀ in
theorem mixed_sample (n : ℕ) (j : Fin r) (w : Fin F.ends.count → Family) :
    sample Z M (mixed s u x n j w) =
      ∑ i, sample Z M (fun _ => (F.ratio.val^3)^(n+1)) *
        (tr).diagram o u x (w i) * read o u x Z M (F.charge s.column rfl) (i,j) := by
  let c := (F.ratio.val^3)^(n+1)
  let f i := scalar o u x (F.charge s.column rfl) (i,j)
  have hf (i) : AnalyticAt ℝ (f i) 0 := analytic o u hx h₀ _ _
  have ha (i) := (analyticAt_const (v := c)).mul (datum_analytic o u hx (w i))
  refine (sample_sum Z M (g := fun i z => c * datum o u x (w i) z * f i z)
    (fun i => (ha i).mul (hf i))).trans ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  refine (sample_mul Z M (ha i) (hf i)).trans ?_
  exact congrArg (· * sample Z M (f i)) (sample_mul Z M (analyticAt_const (v := c)) (datum_analytic o u hx (w i)))

variable {s} {q : ℝ} (h : Slot.Room F q u (F.ratio.val^3)) (p : Slot.Placement F q)
    {S : (τ → ℝ) →L[ℝ] κ → ℝ}

include hx h₀ in
theorem mixed_direct (hS : s.spread = Frame.array S) (O : Family) (n : ℕ) (j : Fin r)
    (w : Fin F.ends.count → Family)
    (hw : ∀ i, (tr).diagram o u x (w i) =
      (tr).diagram o u x (join O (Slot.arm F n (F.lowWord i)))) :
    sample Z M (mixed s u x n j w) = direct s h p S x Z M O n j := by
  have he : direct s h p S x Z M O n j =
      sample Z M (mixed s u x n j (fun i => join O (Slot.arm F n (F.lowWord i)))) :=
    Slot.Grid.congr Z M (level_real h p hx h₀ hS O n j)
  rw [he,mixed_sample s hx h₀,mixed_sample s hx h₀]
  exact Finset.sum_congr rfl fun i _ => congrArg (· * _) (congrArg (_ * ·) (hw i))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density
end
