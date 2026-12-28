module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Ratio.Ground
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Signed.Pair

/-! Recover the physical point field from a two-step ground reading
and the actual lattice kernels chosen by the signed disk construction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Ratio

open Filter
open scoped Topology
open Selection.Threshold (Fiber)
open Mixing (RegularHeat Advances)
open Delete.Exterior (Motion System PointField field_of_aligned)

variable {ι : Type*} {l : Filter ι} [l.NeBot] {N p : ι → ℕ} {P : Fiber}
  [CompleteSpace P.E] {A : Frame P l} {G : Motion P} {χ ψ : P.Charge}
  {R : Requirement P l N} {D : P.E →L[ℝ] P.E} {s t b : ℝ} {J : ℕ}

theorem position (hu : terminal χ D = P.ground χ) (ht : 0 < t) :
    G.L t (t^(-P.bottom χ) • D (P.ground χ)) = G.orbit (P.bottom χ) (P.ground χ) t := by
  rw [output hu,map_smul,map_smul,smul_smul,Motion.orbit,
    Real.mul_rpow (by norm_num) ht.le,mul_comm]

variable (h : System A G N J b) (hn : Tendsto N l atTop) (hh : RegularHeat P)
  (hu : terminal χ (G.terminal 1) = P.ground χ)
  (h₃ : G.H (G.H (P.ground χ)) = (3:ℝ)^(-P.bottom χ) • G.L 3 (P.ground χ))

include h hn hh hu h₃

theorem move (hD : terminal χ D = P.ground χ) (hs : 0 < s) (ht : s < t)
    (hp : Tendsto (fun i => (p i:ℝ) / N i) l (𝓝 (t-s))) :
    Advances (frame A G s) A p (s^(-P.bottom χ) • D (P.ground χ))
      (G.orbit (P.bottom χ) (P.ground χ) t) := by
  have hr := advance h hn hh (two h hn hh (direct h hn hu)) (three h hn hh h₃)
    hs (sub_pos.mpr ht)
  rw [add_sub_cancel] at hr
  have hv := transfer h hn hh (sub_pos.mpr ht) hp (G.orbit (P.bottom χ) (P.ground χ) s)
  rw [hr] at hv
  unfold Advances
  simp only [lift A G hs,position (G := G) hD hs]
  exact hv

theorem field (Y : Signed.Realization (frame A G) χ ψ R) :
    PointField A (G.orbit (P.bottom χ) (P.ground χ)) (P.bottom χ) Y.K :=
  field_of_aligned hn Y.point Y.retained.aligned
    (fun _ _ ht _ hp => move h hn hh hu h₃ Y.A.unit (by positivity) ht hp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Cross.Ratio
end
