module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Layer.Rank
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Move.Period

/-! Normalize the full response at the next letter base before passing
to the drift ideal. Its period defect tends to zero at the reference. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word

open Filter Asymptotics Module Meet Selection.Path Selection.Path.Series
open Move Secant
open scoped Topology

variable {X G K : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup K] [NormedSpace ℝ K]
    {l : Filter ℕ} {w : ℕ → ℝ} {R : Family ℕ X (X →L[ℝ] G)}
    {u : Family ℕ X X} [FiniteDimensional ℝ X] [FiniteDimensional ℝ G]

theorem cancel_limit {T : Family ℕ X (G →L[ℝ] K)} {C : G →L[ℝ] K}
    (hi : Nondegenerate l R) (hdim : finrank ℝ X = finrank ℝ G)
    (h : Tendsto (fun n => origin ((T ⋄ R) n) - C.comp (origin (R n))) l (𝓝 0)) :
    Tendsto (fun n => origin (T n)) l (𝓝 C) := by
  obtain ⟨B,hB,he⟩ := hi.constant hdim
  have ht := h.op_zero_isBoundedUnder_le hB.isBoundedUnder_le
    (fun L M => L.comp M) (fun L M => L.opNorm_comp_le M)
  have hu : Tendsto (fun n => origin (T n) - C) l (𝓝 0) := by
    refine ht.congr' ?_
    filter_upwards [he] with n hn
    rw [Layer.origin_chain,ContinuousLinearMap.sub_comp,ContinuousLinearMap.comp_assoc,
      ContinuousLinearMap.comp_assoc,hn.1]
    rfl
  simpa only [sub_add_cancel,zero_add] using hu.add_const C

/-- The translated insertion is represented to every speed power.
In the drift ideal the same matrix acts on the current response. -/
theorem actual_period (hw : PositiveScale l w) (hu : BoundedCoeff l u)
    (h₀ : (fun n => origin (u n)) =O[l] w)
    (h₁ : Tendsto (fun n => origin (derivative u n)) l (𝓝 0))
    (hR : BoundedCoeff l R) (hR' : BoundedCoeff l (fun n => R (n+1)))
    (ht : Translates l w (fun n => origin (u n)) R (fun n => R (n+1)))
    (hi : Nondegenerate l R) (hdim : finrank ℝ X = finrank ℝ G) :
    ∃ L : Family ℕ X (G →L[ℝ] G), BoundedCoeff l L ∧
      Tendsto (fun n => origin (L n)) l (𝓝 0) ∧
      Close l w ((identity ℕ X G + L) ⋄ R)
        (transfer (fun n => R (n+1)) u ⋄ (identity ℕ X X + derivative u)) ∧
      Modulo l w u (L ⋄ R) (R ⋄ derivative u) := by
  have hK := chain_bounded (transfer_bound hR' hu) (bounded_add bounded_identity (bounded_deriv hu))
  have hp := periodic ht hR hR' hu h₀ hw (Close.refl _)
  obtain ⟨L,hL,hc,hm⟩ := period_matrix hR hK hi hdim hp
  have he := hm.symm.remove_identity
  refine ⟨L,hL,cancel_limit hi hdim ?_,hc,he⟩
  have hb : (fun n => origin (R n)) =O[l] fun _ => (1 : ℝ) := by
    simpa only [pow_zero] using! hR.term_le 0 (fun _ => (0:X))
  have hz : Tendsto (fun n => origin ((R ⋄ derivative u) n)) l (𝓝 0) := by
    simp only [Layer.origin_chain]
    exact h₁.op_zero_isBoundedUnder_le hb.isBoundedUnder_le
      (fun M N => N.comp M) (fun M N => (N.opNorm_comp_le M).trans_eq (mul_comm _ _))
  have hh := he.origin_limit (hw.pos.mono fun _ h => h.le) hw.zero (h₀.trans_tendsto hw.zero)
  simpa only [ContinuousLinearMap.zero_comp,sub_zero,sub_add_cancel,zero_add] using hh.add hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word
end
