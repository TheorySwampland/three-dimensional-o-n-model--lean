module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Kill

/-! The microscopic high differences vanish for every translated finite reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation

open MeasureTheory Filter Reference Reflect.Readout
open scoped Classical Topology

open Meet.Restart (Tight)
open fwdDiff_aux

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {μ : FieldLaw 2} {U : Reader A} {T : ℕ → Tilt A} {P : ℕ → Sensor (Field 2) A}

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] in
theorem removed_eq (X : Removal A) (a : Site) (S : Finset Site) (k : ℕ) (f : Test A) :
    removed X a S k f =
      branch X (StatisticalMechanics.move a S) k (f ∘ Reference.shift a) - branch X S k f := by
  funext z
  simp only [removed,Removal.atOrigin,branch,Pi.sub_apply,Function.comp_assoc,twice,add_comm a z]

theorem difference_sub (x y : Site → ℝ) (a : Site) (p : ℕ) :
    (fwdDiff a)^[p] (x-y) = (fwdDiff a)^[p] x - (fwdDiff a)^[p] y := by
  rw [← coe_fwdDiffₗ_pow,map_sub]

theorem Placement.smooth (h : Placement μ U P T) (hu : Tight U)
    (hd : ∀ p, ∃ K : ℕ, 1 ≤ K ∧ ∃ D : ℝ, 0 < D ∧ Decay μ p K D)
    {δ M B : ℝ} (ht : ∀ m, (T m).Disk δ M) (hb : 0 < B)
    (hc : ∀ᶠ m in atTop, ((T m).zone.card:ℝ) + 1 ≤ B^m) :
    Smooth (fun m => (T m).removal) := by
  intro V f hf k a L hL
  obtain ⟨C,R,_,hr,he⟩ := outer_growth ht hb hc P hL k
  obtain ⟨p,hp⟩ := ((tendsto_pow_atTop_atTop_of_one_lt
    (by norm_num : (1:ℝ) < 2)).eventually_gt_atTop R).exists
  obtain ⟨K,_,D,_,hD⟩ := hd p
  refine ⟨p,fun z => (tendsto_add_atTop_iff_nat 1).mp ?_⟩
  have h₁ := h.kill hu hD hr hp (hf.shift a) hL _ (translated a) k
    (he.mono fun _ hn => hn _) a z
  have h₂ := h.kill hu hD hr hp hf hL (fun n => window (n+1))
    (.of_forall window_succ) k (he.mono fun _ hn => hn _) a z
  simpa only [removed_eq,difference_sub,Pi.sub_apply,sub_zero] using h₁.sub h₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation
end
