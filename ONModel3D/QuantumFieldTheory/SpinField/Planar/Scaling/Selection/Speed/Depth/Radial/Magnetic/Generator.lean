module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word.Profile
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word.Normal
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Word.Translation

/-! The common experiment identifies the next detector column with the
letter update. Its normalized substitution is the same step as the one
read from the limiting orbit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic

open Filter Module Reference Meet MvPowerSeries
open Meet.Detection Meet.Posterior Meet.Trajectory Meet.Resolvent
open Layer.Word (Common Limits profile generator generator_zero series test)
open scoped Classical Topology

variable {A X ι : Type} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [Fintype A] [MeasurableSpace A]
  {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {B : Reading.Tests A E}
  {t : Base ℕ V (E →L[ℝ] ℝ)} {l : Filter ℕ} [l.NeBot] {n : ℕ → ℕ}
  {r : ℕ → FormalMultilinearSeries ℝ X (Sequence (V × (E →L[ℝ] ℝ)))}
  {P : ℤ → FormalMultilinearSeries ℝ X (V × (E →L[ℝ] ℝ))}
  {b : Basis ι ℝ X} {D : Detector A X} {q : Letters A} {c : ℕ} {K : Channel c A}

private theorem profile_base
    (hr : Orbit.Motion l (reading V (B.cylinders.operator D)) r P)
    (hu : Limits l b (B.cylinders.words t r) (profile b B q P))
    (j : ℤ) (x : Letter.Pattern A) :
    constantCoeff (profile b B q P j x) = Letter.frequency q x := by
  let u := Reference.Substitution.scalar b ((test V B.cylinders x).compFormalMultilinearSeries (P j))
  have h : C (Letter.frequency q x) + u = C (constantCoeff (profile b B q P j x)) + u :=
    hu.symbol hr j x
  have he := congrArg (fun v : MvPowerSeries ι ℝ => constantCoeff v) (add_right_cancel h)
  simpa only [constantCoeff_C] using he.symm

variable [MeasurableSingletonClass A]

private theorem next_detector (hl : l ≤ atTop)
    (hfix : Common b K D q (profile b B q P))
    (hu : Limits l b (B.cylinders.words t r) (profile b B q P))
    (x : ↥D.sites → A) :
    profile b B q P 1 ⟨D.sites, x⟩ =
      Letter.update K _ (profile b B q P 0) ⟨D.sites, x⟩ := by
  obtain ⟨e, τ, hτ, hfit⟩ := hfix
  have h₁ := (hfit l _ hl hu).2
  ext d
  let f (s : ℕ) := e.weight d (τ s) (fun i =>
    Letter.frequency (K.push (e.law (τ s) i)) ⟨D.sites, x⟩)
  have herror : Tendsto (fun s => coeff d (series b (B.cylinders.words t r) s 1 ⟨D.sites, x⟩) - f s)
      l (𝓝 0) := h₁ x d
  have hread : Tendsto f l
      (𝓝 (coeff d (Letter.update K _ (profile b B q P 0) ⟨D.sites, x⟩))) :=
    ((e.before.next K) ⟨D.sites, x⟩ d).comp (hτ.mono_left hl)
  have h := herror.add hread
  simp only [sub_add_cancel, zero_add] at h
  exact tendsto_nhds_unique (hu 1 ⟨D.sites, x⟩ d) h

/-- The force of the actual letter update is the generator of the
limiting orbit in the same detector coordinates. -/
theorem generator_eq (hl : l ≤ atTop)
    (hfix : Common b K D q (profile b B q P))
    (hr : Orbit.Motion l (reading V (B.cylinders.operator D)) r P)
    (hs : Compare.Response l n t B.mass (B.cylinders.operator D) r)
    (hu : Limits l b (B.cylinders.words t r) (profile b B q P)) :
    Letter.force K b D (profile b B q P 0) = generator b (reading V (B.cylinders.operator D)) P := by
  let p := profile b B q P
  let F := generator b (reading V (B.cylinders.operator D)) P
  have hsubst := hasSubst_of_constantCoeff_zero (Letter.step_zero (generator_zero b hr))
  let T : MvPowerSeries ι ℝ →ₐ[ℝ] MvPowerSeries ι ℝ := substAlgHom hsubst
  have hstep : p 1 = T ∘ p 0 := by
    funext x
    exact (hu.translate hr (fun j w => (profile_base hr hu j w).trans (profile_base hr hu 0 w).symm)
      0 x).trans (substAlgHom_apply hsubst _).symm
  have hcol : Letter.column b D _ (p 1) = Letter.column b D _ (Letter.update K _ (p 0)) := by
    funext i
    rw [Letter.column_apply, Letter.column_apply]
    exact Finset.sum_congr rfl fun x _ =>
      congrArg (fun z => z * algebraMap ℝ (MvPowerSeries ι ℝ) (b.repr (D.test x) i))
        (next_detector hl hfix hu x)
  change Letter.force K b D (p 0) = F
  funext i
  have hnormal : Letter.column b D _ (p 0) i =
      C (constantCoeff (Letter.column b D _ (p 0) i)) + MvPowerSeries.X i := hu.normal hs i
  have hc : T (C (constantCoeff (Letter.column b D _ (p 0) i))) =
      C (constantCoeff (Letter.column b D _ (p 0) i)) := T.commutes _
  rw [Letter.force, Pi.sub_apply, ← hcol, hstep, ← Letter.column_map, Function.comp_apply,
    hnormal, map_add, hc, show T (MvPowerSeries.X i) = Letter.step F i from substAlgHom_X hsubst i,
    Letter.step, ← add_assoc, add_sub_cancel_left]

/-- Each pattern uses the force of the same letter update at every
integer shift of the limiting profile. -/
theorem profile_step (hl : l ≤ atTop)
    (hfix : Common b K D q (profile b B q P))
    (hr : Orbit.Motion l (reading V (B.cylinders.operator D)) r P)
    (hs : Compare.Response l n t B.mass (B.cylinders.operator D) r)
    (hu : Limits l b (B.cylinders.words t r) (profile b B q P)) :
    ∀ j x, profile b B q P (j + 1) x =
      subst (Letter.step (Letter.force K b D (profile b B q P 0))) (profile b B q P j x) := by
  rw [generator_eq hl hfix hr hs hu]
  exact hu.translate hr (fun j x => (profile_base hr hu j x).trans (profile_base hr hu 0 x).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic
end
