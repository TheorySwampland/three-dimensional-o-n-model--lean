module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Chord.Switch
import Mathlib.Tactic.Linarith

/-! A local comparison inside the tangent ball suffices on the
entire physical strip. Its size is independent of the lattice scale. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Chord

open Set Real
open Loop.Probe.Tip.Chart
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Loop.Probe

variable {p N t ε : ℝ} {j : End} {z : ℂ} {A : Set ℂ}

theorem size (hp : Small p) (hb : p ≤ 1/100000)
    (hN : 0 < N) (ht : t ∈ range p j) (hz : z ∈ Strip.window (span p N)) :
    ‖motion p N t z‖ ≤ 32*p*N := by
  have hm := meet_mem hp ht
  have hv := height hp hb ht (Ioo_subset_Icc_self hm)
  rw [profile_front le_rfl,seam_value hp ht] at hv
  rw [motion,(rotation _).norm_map]
  refine (norm_sub_le _ _).trans ((add_le_add (Complex.norm_le_abs_re_add_abs_im _)
    (Complex.norm_le_abs_re_add_abs_im _)).trans ?_)
  have h₀ := hz.1
  have h₁ := hz.2
  unfold span at h₀ h₁
  rw [abs_of_pos h₀.1]
  dsimp only [Front.point]
  rw [mul_assoc N t (sin _),mul_assoc N t (cos _ - 1),abs_mul N _,abs_mul N _,abs_of_pos hN,
    show t*sin (angle p t) = meet p t from rfl, abs_of_pos hm.1]
  linarith only [h₀.2,h₁,mul_le_mul_of_nonneg_left hm.2.le hN.le,
    mul_le_mul_of_nonneg_left hv hN.le,mul_pos hp.pos hN]

theorem recognize (hp : Small p) (hb : p ≤ 1/100000)
    (hN : 0 < N) (ht : t ∈ range p j)
    (hA : MeasurableSet A) (hε : 32*p ≤ ε)
    (h : ∀ w : ℂ, ‖w‖ ≤ ε*N → (w ∈ A ↔ w ∈ localSet (N*t) (N*other p t))) :
    Matches p N t (motion p N t ⁻¹' A) := by
  have he (z : ℂ) (hz : z ∈ Strip.window (span p N)) :
      motion p N t z ∈ A ↔ z.im < roof p N t z.re :=
    (h _ ((size hp hb hN ht hz).trans (mul_le_mul_of_nonneg_right hε hN.le))).trans
      (local_iff hp hb hN ht hz)
  exact ⟨(continuous_motion ..).measurable hA,fun z hz => (he z hz).mpr,
    fun z hz hw => ((he z hz).mp hw).le⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Chord
