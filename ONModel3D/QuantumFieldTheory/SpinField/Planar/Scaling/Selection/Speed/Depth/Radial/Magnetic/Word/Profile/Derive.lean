module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile.Uniform

/-! The scalar estimate on any bounded collection of marks and legs
recovers the weighted coefficient in norm along the original visit
filter. No subsequence is selected. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile

open Filter Meet Meet.Weight Residue Residue.Restriction
open Network Finset Real
open scoped Topology

variable {κ X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {l : Filter ℕ} {F : Flow.Frame κ} {A u : ℕ → ℝ} {N : ℕ → ℕ} {β C : ℝ}
    {v : FormalMultilinearSeries ℝ ℝ X} {k : ℕ} {z : Table.Map F.Tone}
    {p : ℕ → ℕ → F.Tone → X → WordJet.Direction}
    {f : ℕ → ℕ → FormalMultilinearSeries ℝ X (Table.Map F.Tone)}
    {raw : ℕ → FormalMultilinearSeries ℝ X (Table.Map F.Tone)}

theorem Estimates.limit [l.NeBot] (h : Estimates l F β p v k z)
    (hf : ∀ j D, (Set.range fun t : Signal.Part F D => fun s => p s j t.val).Finite)
    (hC : 1 ≤ C) (hc : 1 ≤ F.cost) (hβ : 0 ≤ β)
    (ha : PositiveScale l u) (hr : Room l u A N)
    (hm : Layer.Matches l (Layer.chart F) A N (Layer.weigh F β (Arm.layers p)) f C)
    (he : ∀ i, Level l ((Layer.chart F).degree X i) A N
      (fun s => raw s i) (fun s j => f s j i)) :
    Tendsto (fun s => ((raw s).comp v).coeff k) l (𝓝 z) := by
  obtain ⟨hA,hN⟩ := Residue.Depth.room_limit ha hr
  refine promote ha hr he fun D ε hε => ?_
  let r := exp (|log (Flow.markPrice F.ratio.val)| * D)
  have hr' : 0 < r := exp_pos _
  filter_upwards [h.uniformly hf D (div_pos hε hr'),eventually_ge_atTop
    (Meet.Weight.start C D)] with j hj hD
  filter_upwards [hj,hA.eventually_ge_atTop D,hN.eventually_ge_atTop j,
    read_arc hm v k] with s hs h₁ h₂ hv t ht
  change F.size t ≤ D at ht
  have ht' := hv t (ht.trans h₁) j (mem_Icc.mpr ⟨(start_mono hC ht).trans hD,h₂⟩)
  change ‖((f s j).comp v).coeff k t - z t‖ ≤ ε
  have hh : (Layer.load F β t)⁻¹ ≤ r := (Layer.inverse_bound hc hβ t).trans
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht (abs_nonneg _)))
  have hl := Layer.load_pos F β t
  have heq : (Layer.load F β t)⁻¹ * arc v k (p s j t) - z t =
      (Layer.load F β t)⁻¹ * (arc v k (p s j t) - Layer.load F β t * z t) := by
    rw [mul_sub,inv_mul_cancel_left₀ hl.ne']
  simp only [ht',heq]
  rw [norm_mul,Real.norm_of_nonneg (inv_pos.mpr hl).le,← dist_eq_norm]
  exact (mul_le_mul hh (hs t ht) dist_nonneg hr'.le).trans_eq (by rw [mul_comm,div_mul_cancel₀ _ hr'.ne'])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Profile
end
