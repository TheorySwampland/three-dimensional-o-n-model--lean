module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Change.Transfer

/-! Build the magnetic coordinate arrays from the corrected table
in the letter coordinate. All choices away from the visiting filter
are irrelevant to the estimates. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Series

open Filter Meet FormalMultilinearSeries

variable {ι X E V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {l : Filter ι} {w : ι → ℝ} {P : V →L[ℝ] E}
  {raw Y : Family ι X V} {u : Family ι X X} {b : Family ι X E}
  {A : Family ι X (X →L[ℝ] E)}

theorem exists_coordinates (hu : BoundedCoeff l u) (hY : BoundedCoeff l Y)
    (hb : BoundedCoeff l b) (ht : Multiple l w (Y-raw) u) (hs : Factor l w b u A)
    (hp : LowerBound l (fun s => centered (P.compFormalMultilinearSeries (Y s))))
    (hdim : Module.finrank ℝ X = Module.finrank ℝ E) :
    ∃ (φ : Family ι X E) (ψ : Family ι E X) (T : Family ι E V) (g : Family ι E E),
      Reversion l φ ψ ∧ Coordinates l w P raw u φ T g ∧
      φ =ᶠ[l] (fun s => centered (P.compFormalMultilinearSeries (Y s))) ∧
      T =ᶠ[l] (fun s => (Y s).comp (ψ s)) ∧
      g = (fun s => (b s).comp (ψ s)) ∧
      (fun s => (T s).comp (φ s)) =ᶠ[l] Y ∧
      (fun s => (g s).comp (φ s)) =ᶠ[l] b ∧
      Factor l w (fun s => (g s).comp (φ s)) u A := by
  classical
  let v := fun s => centered (P.compFormalMultilinearSeries (Y s))
  obtain ⟨ψ, r⟩ := exists_reversion (centered_bounded (bounded_linear P hY))
    (fun _ => centered_zero _) hp hdim
  let ok := fun s => (ψ s).comp (v s) = FormalMultilinearSeries.id ℝ X 0
  let φ := fun s => if ok s then v s else 0
  let T := fun s => if ok s then (Y s).comp (ψ s) else 0
  let g := fun s => (b s).comp (ψ s)
  have hφ : φ =ᶠ[l] v := r.left.mono fun s hs => ite_eq_left (show ok s from hs)
  have hT : T =ᶠ[l] fun s => (Y s).comp (ψ s) :=
    r.left.mono fun s hs => ite_eq_left (show ok s from hs)
  have hrev : Reversion l φ ψ := by
    refine ⟨bounded_congr r.forward hφ.symm, r.backward, ?_, r.origin, ?_, ?_⟩
    · intro s
      by_cases hi : ok s
      · simpa only [φ, ite_eq_left hi] using r.center s
      simp only [φ, ite_eq_right hi, FormalMultilinearSeries.zero_apply]
    · filter_upwards [r.left, hφ] with s hi hs
      rw [hs]
      exact hi
    filter_upwards [r.right, hφ] with s hi hs
    rw [hs]
    exact hi
  have hread : (fun s => (T s).comp (φ s)) =ᶠ[l] Y := by
    filter_upwards [hT, hrev.left] with s h₁ h₂
    rw [h₁, comp_assoc, h₂, comp_id]
  have hstep : (fun s => (g s).comp (φ s)) =ᶠ[l] b := hrev.swap.recover b
  have hA := hs.congr hstep.symm EventuallyEq.rfl EventuallyEq.rfl
  refine ⟨φ, ψ, T, g, hrev, ?_, hφ, hT, rfl, hread, hstep, hA⟩
  refine ⟨hu, hrev.forward, bounded_congr (bounded_comp r.backward hY) hT.symm,
    bounded_comp r.backward hb, hrev.center, ?_, ?_, ?_, factor_iff.mpr ⟨_, hA⟩⟩
  · obtain ⟨C, hc, he⟩ := hp
    refine ⟨C, hc, ?_⟩
    filter_upwards [he, hφ] with s h₁ h₂
    rw [h₂]
    exact h₁
  · intro s i hi x
    by_cases h : ok s
    · simp only [φ, T, ite_eq_left h, comp_assoc, show (ψ s).comp (v s) = _ from h, comp_id]
      change centered _ i _ = _
      rw [centered, ite_eq_right hi.ne']
      rfl
    simp only [φ, T, ite_eq_right h, FormalMultilinearSeries.comp, _root_.sum_apply,
      compAlongComposition_apply, FormalMultilinearSeries.zero_apply, _root_.zero_apply,
      Finset.sum_const_zero, map_zero]
  obtain ⟨B, hB⟩ := factor_iff.mp ht
  exact factor_iff.mpr ⟨B, hB.congr (hread.symm.sub (EventuallyEq.rfl (f := raw)))
    EventuallyEq.rfl EventuallyEq.rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Series
