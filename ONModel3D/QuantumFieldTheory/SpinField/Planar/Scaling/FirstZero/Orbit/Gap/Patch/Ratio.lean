module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.General
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Joint
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Point.Isolate.Continuity

/-! At a returning radius, one pair reads the relative covariance
and two pairs control both nearby negative labels. The tolerance
is fixed at the reference displacement before choosing the radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Gap

open Collision Filter QFTInfra.Foundation
open Cloud (Close)

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
    {Γ : Ring.Gauge} {q : Cycle} {θ : Point 2} {ε : ℝ}

theorem return_one_at (h : SelectedAt ν S z μ Γ q) (ht : 0 ≠ θ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ r in (q.radial : Filter ℝ), ∀ v : Point 2,
      dist v (r • θ) < r*δ → |Γ.kernel 0 v / Γ.radial r - Γ.kernel 0 θ| < ε := by
  obtain ⟨η,hη,hr⟩ := h.inner 1 ht (half_pos hε)
  refine ⟨min η ‖θ‖, lt_min hη (norm_pos_iff.mpr ht.symm), ?_⟩
  filter_upwards [hr,q.radial_pos] with r hR hp v hv
  have hv₀ : 0 ≠ v := by
    rintro rfl
    rw [dist_zero_left, norm_smul, Real.norm_of_nonneg hp.le] at hv
    exact hv.not_ge (mul_le_mul_of_nonneg_left (min_le_right _ _) hp.le)
  have hn : ([(0 : Point 2)] ++ [v]).Nodup := by simp [hv₀]
  have hd := hR (fun _ => 0) (fun _ => v)
    (by simpa only [List.ofFn_const,List.replicate_one] using hn)
    (fun _ => by simpa only [smul_zero,dist_self] using mul_pos hp hη)
    (fun _ => hv.trans_le (mul_le_mul_of_nonneg_left (min_le_left _ _) hp.le))
  simp only [List.ofFn_const,List.replicate_one,pow_one,← joint_of_nodup_on h.toSnapshot hn,
    h.joint_pair hv₀,← h.pair ht] at hd
  have hg := Γ.positive hp
  rw [div_sub' hg.ne', abs_div, abs_of_pos hg, div_lt_iff₀ hg, mul_comm ε]
  exact hd.trans_lt (mul_lt_mul_of_pos_left (half_lt_self hε) hg)

theorem return_two_at (h : SelectedAt ν S z μ Γ q) (ht : 0 ≠ θ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ r in (q.radial : Filter ℝ), ∀ v w : Point 2,
      dist v (r • θ) < r*δ → dist w (r • θ) < r*δ →
      Estimate q.main ν z [0,0] [v,w] (Γ.radial r ^ 2 * reading μ 2 0 θ)
        (Γ.radial r ^ 2 * ε) := by
  obtain ⟨η,hη,hr⟩ := h.inner 2 ht hε
  refine ⟨η/2, half_pos hη, ?_⟩
  filter_upwards [hr,q.radial_pos] with r hR hp v w hv hw
  refine ⟨r*(η/2), mul_pos hp (half_pos hη), fun P N hi hP hN => ?_⟩
  have ha : Close (r*η) P (List.ofFn (fun _ : Fin 2 => r • (0 : Point 2))) := by
    rw [List.ofFn_const,smul_zero]
    exact hP.mono (mul_le_mul_of_nonneg_left (half_le_self hη.le) hp.le)
  have hb : Close (r*η) N (List.ofFn (fun _ : Fin 2 => r • θ)) := by
    have hh : Close (r*(η/2)) [v,w] [r • θ,r • θ] :=
      List.Forall₂.cons hv (List.Forall₂.cons hw List.Forall₂.nil)
    rw [List.ofFn_const]
    simpa only [← mul_add,add_halves] using! hN.trans hh
  obtain ⟨p,rfl,hp'⟩ := ha.tuple
  obtain ⟨n,rfl,hn⟩ := hb.tuple
  exact hR p n hi hp' hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Gap
