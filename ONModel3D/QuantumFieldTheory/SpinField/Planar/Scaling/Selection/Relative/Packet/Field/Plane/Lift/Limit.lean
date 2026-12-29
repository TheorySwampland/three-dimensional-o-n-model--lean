module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Lift.Table

/-! The partial readings are Cauchy on the full letter Hilbert
space by consistency and the finite projection Pythagorean identity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Lift

open Critical Filter MeasureTheory Reference Meet.Reading Meet.Reading.Orbit
open Equator.Rigid (normalizedLaw)
open scoped Classical Topology ENNReal

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m : ℕ} (v : Model Q Δ m A) {j n : ℕ}

theorem stage_restrict (h : j ≤ n) (F : Hilbert v.q) :
    stage v n ((source v.fixed).localize (box j) F) = stage v j F := by
  rw [Sample.localize_apply,Sample.projection]
  exact stage_expand v (cubes.increase (Nat.succ_le_succ h))
    (fun x => (source v.fixed).average (box j) x F)

theorem stage_cauchy (F : Hilbert v.q) : CauchySeq (fun n => stage v n F) := by
  let P (n : ℕ) := (source v.fixed).localize (box n) F
  let a (n : ℕ) := ‖P n‖ ^ 2
  have ht (i j : ℕ) (h : i ≤ j) : ‖P i - P j‖ ^ 2 = a j - a i := by
    have he := (source v.fixed).pythagoras (box i) (P j)
    have hi : box i ⊆ box j := cubes.increase (Nat.succ_le_succ h)
    rw [show (source v.fixed).localize (box i) (P j) = P i from
      (source v.fixed).localize_small hi F] at he
    exact he
  have hm : Monotone a := fun i j h => sub_nonneg.mp ((sq_nonneg _).trans_eq (ht i j h))
  have hb : BddAbove (Set.range a) := by
    refine ⟨‖F‖^2,Set.forall_mem_range.mpr fun n => ?_⟩
    exact pow_le_pow_left₀ (norm_nonneg _) ((source v.fixed).localize_norm (box n) F) _
  refine cauchySeq_of_le_tendsto_0' (fun n => Real.sqrt ((⨆ j, a j) - a n)) ?_ ?_
  · intro i j h
    rw [dist_eq_norm,← stage_restrict v h F,← stage_restrict v (le_refl j) F,← map_sub]
    refine (stage_norm v j _).trans ?_
    rw [← Real.sqrt_sq (norm_nonneg (P i - P j)),ht i j h]
    exact Real.sqrt_le_sqrt (sub_le_sub (le_ciSup hb j) le_rfl)
  simpa only [sub_self,Real.sqrt_zero] using
    ((tendsto_const_nhds (x := ⨆ j, a j)).sub (tendsto_atTop_ciSup hm hb)).sqrt

theorem exists_lift :
    ∃ L : Hilbert v.q →L[ℝ] Radial.Ambient Q,
      ∀ F, Tendsto (fun n => stage v n F) atTop (𝓝 (L F)) := by
  choose z hz using fun F => cauchySeq_tendsto_of_complete (stage_cauchy v F)
  let L : Hilbert v.q →ₗ[ℝ] Radial.Ambient Q :=
    { toFun := z
      map_add' := fun x y => tendsto_nhds_unique (hz (x+y))
        (((hz x).add (hz y)).congr fun n => (map_add (stage v n) x y).symm)
      map_smul' := fun c x => tendsto_nhds_unique (hz (c • x))
        (((hz x).const_smul c).congr fun n => (map_smul (stage v n) c x).symm) }
  exact ⟨L.mkContinuous 1 (fun F => by
    rw [one_mul]
    exact le_of_tendsto (hz F).norm (.of_forall fun n => stage_norm v n F)),hz⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Lift
end
