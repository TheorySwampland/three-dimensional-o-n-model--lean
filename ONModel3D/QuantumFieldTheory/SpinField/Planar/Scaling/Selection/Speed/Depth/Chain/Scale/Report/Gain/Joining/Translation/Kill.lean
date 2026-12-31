module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Damping

/-! Pass the same deleted set through every point in a high forward difference. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation

open MeasureTheory Filter Reference Reflect.Readout
open scoped Classical Topology

open Meet.Restart (Tight)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {μ : FieldLaw 2} {U : Reader A} {T : ℕ → Tilt A} {P : ℕ → Sensor (Field 2) A}
    {L p K : ℕ} {C R D : ℝ} {V : Finset Site} {f : Test A}

def branch (X : Removal A) (S : Finset Site) (k : ℕ) (f : Test A) (x : Site) :=
  X.read S k (f ∘ Reference.shift x)

omit [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] in
theorem twice (f : Test A) (x y : Site) :
    f ∘ Reference.shift x ∘ Reference.shift y = f ∘ Reference.shift (x+y) := by
  have he : Reference.shift (A := A) x ∘ Reference.shift y = Reference.shift (x+y) := by
    funext w i
    simp only [Reference.shift,Function.comp_apply,← add_assoc,add_comm x y]
  rw [he]

theorem Placement.kill (h : Placement μ U P T) (hu : Tight U)
    (hd : Decay μ p K D) (hr : 0 < R) (hp : R < 2^p) (hf : Reads V f)
    (hL : 16 ≤ L) (S : ℕ → Finset Site) (hs : ∀ᶠ n in atTop, window n ⊆ S n)
    (k : ℕ) (hb : ∀ᶠ n in atTop, ∀ ω, |outer T P L S k n ω| ≤ C * R^n)
    (a z : Site) :
    Tendsto (fun n => ((fwdDiff a)^[p]
      (branch (T (L*(n+1))).removal (S n) k f)) z) atTop (𝓝 0) := by
  let F (n : ℕ) (y : Site) := branch (T (L*(n+1))).removal (S n) k f (z+y)
  let G (n : ℕ) := pairing μ (value U.sensor (f ∘ Reference.shift z)) (outer T P L S k n)
  have he (y : Site) : ∀ᶠ n in atTop, F n y = G n y := by
    filter_upwards [h.pair (hf.shift z) hL S hs k y] with n hn
    rw [Function.comp_assoc,twice] at hn
    exact hn
  refine (damping hd hr hp hu (hf.shift z) a (h.outer_known hL hs k) hb).congr' ?_
  filter_upwards [eventual_difference a p he 0] with n hn
  rw [difference_move _ a z]
  exact hn.symm

theorem translated (a : Site) :
    ∀ᶠ n in atTop, window n ⊆ StatisticalMechanics.move a (window (n+1)) := by
  filter_upwards [window_contains {-a}] with n hn
  have ha := hn (Finset.mem_singleton_self (-a))
  intro x hx
  have he := shift_window ha ((StatisticalMechanics.mem_move (-a) x).mpr hx)
  simpa only [add_neg_cancel_left] using (StatisticalMechanics.mem_move a (-a+x)).mpr he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation
end
