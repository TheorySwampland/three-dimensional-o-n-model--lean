module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Reduction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Ordinary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Real

/-! The same two probes and exterior reading give the local pairing criterion at a real law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark

open Letter.Period.Magnetic Slot

variable {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {F : Frame κ} {u γ Δ : ℝ} {η : Wide} {o : F.Tables} {k : ℕ}
local notation "x₀" => F.slice o η.width

theorem real_reads (h : Room F u η γ) (p : Placement F u)
    (s : SpectralWindow o η Δ γ) (I : Fin 2 → Mass F u) (O : Mass F u →L[ℝ] ℝ) (c : Fin 2)
    {L : Space ℝ →ₗ[ℝ] ℝ} {a : Chain κ ℝ (Space ℝ)} {P : Fin 2 → Space ℝ →ₗ[ℝ] ℝ}
    {w : Fin 2 → Space ℝ} {V : Space ℝ →ₗ[ℝ] ℝ}
    (ha : Radial L F.ratio a)
    (hi : Color L F.ratio P w ((factor o η x₀)^(2*k)))
    (hb : Balanced L)
    (t : Short.Leading (moment L) F.ratio γ (factor o η x₀)⁻¹)
    (hp : ∀ i, realRecord (h.ordinary p o (I i) (h.probe o k i x₀)) =
      (a.weighted γ).record (w i) (P i))
    (ho : V ∈ outside L)
    (hv : realRecord (h.ordinary p o (I c) O) = (a.weighted γ).record (w c) V)
    (hφ : O (h.phi p o c x₀) = V (phi ℝ c)) :
    h.RealReads p o k I O c (fun n => V ((radial ℝ F.ratio^n) (w c))) := by
  have he : 1 < γ * (factor o η x₀)⁻¹ := by
    rw [s.gauge.initial,← div_eq_mul_inv]
    exact (one_lt_div (Real.rpow_pos_of_pos F.ratio.property _)).mpr s.gap
  obtain ⟨b,hr⟩ := reduction ha hi hb t (expands_real he)
  refine ⟨b,fun i => ?_,?_⟩
  · obtain ⟨z,r,hz⟩ := hr i _ (hi.exterior i)
    refine ⟨z,r,(fun n => γ^n * P i ((radial ℝ F.ratio^n) (w i))),_,?_,hi.normal b i⟩
    apply Mark.ordinary
    rw [hp]
    exact hz
  obtain ⟨y,q,hy⟩ := hr c V ho
  refine ⟨y,q,?_⟩
  apply Mark.ordinary
  rw [hv,hφ]
  exact hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark
end
