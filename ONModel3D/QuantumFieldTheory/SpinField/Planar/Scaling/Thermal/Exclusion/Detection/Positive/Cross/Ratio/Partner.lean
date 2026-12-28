module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Ratio.Calibration
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Block.Angle

/-! If inversion preserves the radial heat spectrum, no separate
measurements of inverted vectors are needed. Changing the sign of
a real normalized ground vector leaves both scalar tests unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Ratio

open Filter
open scoped Topology InnerProductSpace
open Selection.Threshold (Fiber level)
open Signed (Sector Label)
open Block (opposite)
open Delete.Exterior (Motion)

variable {ι Γ : Type*} [AddCommGroup Γ] {l : Filter ι} {N : ι → ℕ}
  {P : Fiber} [CompleteSpace P.E] {A : Frame P l} {G : Motion P}
  {x : P.E} {d : ℝ} {m : ℕ} {H : Sector P Γ} {k : Label Γ}

theorem Probe.neg (hp : Probe A G N m d x) : Probe A G N m d (-x) := by
  constructor
  · simpa only [evolved,map_neg,norm_neg] using hp.energy
  simpa only [evolved,map_neg,inner_neg_left,inner_neg_right,neg_neg] using hp.overlap

theorem partner
    (hc : G.Charge (H.charge k) (H.adjoint k)) (he : H.adjoint k = H.charge (opposite k))
    (hj : ∀ z, G.J (P.heat z) = P.heat (G.J z)) :
    G.J (P.ground (H.charge k)) = P.ground (H.charge (opposite k)) ∨
    G.J (P.ground (H.charge k)) = -P.ground (H.charge (opposite k)) := by
  have hd : P.bottom (H.charge (opposite k)) = P.bottom (H.charge k) := he ▸ H.equal k
  have hp : P.project (H.charge (opposite k)) (G.J (P.ground (H.charge k))) =
      G.J (P.ground (H.charge k)) := by rw [← he,← hc.flip,P.own]
  have hn : G.J (P.ground (H.charge k)) ∈ level P.heat (P.bottom (H.charge (opposite k))) := by
    rw [hd]
    refine Module.End.mem_eigenspace_iff.mpr ?_
    change P.heat _ = _
    rw [← hj,show P.heat (P.ground (H.charge k)) = _ from
      Module.End.mem_eigenspace_iff.mp (P.eigen (H.charge k)),map_smul]
  obtain ⟨c,hc'⟩ := H.simple _ _ hn hp
  have h₁ := G.mirror_norm (P.ground (H.charge k))
  rw [hc',norm_smul,Real.norm_eq_abs,P.unit,P.unit,mul_one] at h₁
  rcases le_total 0 c with hs | hs
  · rw [abs_of_nonneg hs] at h₁
    exact Or.inl (by rw [hc',h₁,one_smul])
  rw [abs_of_nonpos hs] at h₁
  exact Or.inr (by rw [hc',show c = -1 from neg_eq_iff_eq_neg.mp h₁,neg_one_smul])

theorem calibrate
    (h : ∀ k, Probe A G N 1 (P.bottom (H.charge k)) (P.ground (H.charge k)) ∧
      Probe A G N 2 (P.bottom (H.charge k)) (P.ground (H.charge k)))
    (hc : G.Charge (H.charge k) (H.adjoint k)) (he : H.adjoint k = H.charge (opposite k))
    (hj : ∀ z, G.J (P.heat z) = P.heat (G.J z)) :
    Calibration A G N (H.charge k) := by
  obtain ⟨ha,hb⟩ := h (opposite k)
  rw [← he,H.equal] at ha hb
  rcases partner hc he hj with hu | hu
  · rw [← he] at hu
    exact ⟨by rwa [hu],(h k).2,by rwa [hu]⟩
  rw [← he] at hu
  exact ⟨by rw [hu]; exact ha.neg,(h k).2,by rw [hu]; exact hb.neg⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Ratio
end
