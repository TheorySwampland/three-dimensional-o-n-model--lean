module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Compare.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Resolvent.Right

/-! A fixed detector selects a unique orbit of the limiting linear pencil. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Orbit

open Filter Meet Meet.Trajectory Meet.Green Meet.Resolvent
open scoped Topology

variable {ι H G X : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter ι} {k : ℕ}

variable {L R : H →L[ℝ] G} {P D : H →L[ℝ] X} {ρ K : ℝ} {M : Mode L R P ρ K}
    {z w : ℤ → H}

omit [NormedSpace ℝ H] in
theorem mild_sub (hz : Mild (pure ()) (fun _ => z)) (hw : Mild (pure ()) (fun _ => w)) :
    Mild (pure ()) (fun _ i => z i - w i) :=
  (hz.norm.add hw.norm).mono (Eventually.of_forall fun _ _ => norm_sub_le _ _)

/-- Every subexponentially bounded solution of the homogeneous equation
is a constant neutral mode. No completeness of the state space is required. -/
theorem neutral (hm : Right M) (hρ : 0 < ρ) (hK : 0 ≤ K)
    (hz : Mild (pure ()) (fun _ => z)) (he : ∀ i, R (z (i+1)) = L (z i)) (j : ℤ) :
    z j = M.anchor (P (z 0)) := by
  have h₀ := half_pos hρ
  have hi := (M.response hK).kernel.inverse h₀ (half_lt_self hρ) (hK.trans (modeCost_ge _ hK))
  have hb := mild_sub hz (Mild.const (pure ()) (M.anchor (P (z 0))))
  apply sub_eq_zero.mp
  refine tendsto_nhds_unique tendsto_const_nhds
    (Compare.pin hi h₀ (add_nonneg (norm_nonneg _) (norm_nonneg _))
      (equation_bound L R) hb ?_ ?_ j)
  · simp only [map_sub,hm.anchor,sub_self]
    exact tendsto_const_nhds
  intro i
  simp only [equation_apply,map_sub,hm.fixed,he,sub_self]
  exact tendsto_const_nhds

theorem determined (hm : Right M) (hD : ∀ x, D (M.anchor x) = x)
    (hρ : 0 < ρ) (hK : 0 ≤ K) (hz : Mild (pure ()) (fun _ => z))
    (hw : Mild (pure ()) (fun _ => w)) (hc : D (z 0) = D (w 0))
    (he : ∀ i, R (z (i+1)) - L (z i) = R (w (i+1)) - L (w i)) :
    z = w := by
  have hr (i : ℤ) : R (z (i+1) - w (i+1)) = L (z i - w i) := by
    rw [map_sub,map_sub,← sub_eq_zero,sub_sub_sub_comm,he i,sub_self]
  have hx := neutral hm hρ hK (mild_sub hz hw) hr
  have h₀ := congrArg D (hx 0)
  rw [hD,map_sub,hc,sub_self] at h₀
  exact funext fun j => sub_eq_zero.mp ((hx j).trans (by rw [← h₀,map_zero]))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Orbit
end
