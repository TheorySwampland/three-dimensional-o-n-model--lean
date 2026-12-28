module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Family
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Assembly
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Patch
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Triple

/-! The same positive lower bound survives at every fixed sufficiently
large dyadic gap and on every free tail. Thus a failed return test
yields an entire family of non-Gaussian laws with a surviving square. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return

open Critical Filter NonGaussian
open Collision (moment repeated DoubleCollision)
open Collision.Fusion (near far target target_ne_zero near_concentrates far_concentrates)
open FirstZero.Return (Tail)
open scoped Topology

variable {D c M : ℝ} {s : Schedule D} {F : Tail → FieldLaw 2}

structure Positive (F : Tail → FieldLaw 2) (ε : ℝ) : Prop where
  pos : 0 < ε
  lower : ∀ (U : Tail) (d : ℕ), 10 ≤ d → ε ≤ repeated (F U) 2 (near d) (far d)

theorem Positive.not_double {ε : ℝ} (h : Positive F ε) (U : Tail) :
    ¬ DoubleCollision (F U) := by
  intro hd
  have ht := (Complex.continuous_re.tendsto _).comp
    (hd 0 target target_ne_zero.symm near far near_concentrates far_concentrates)
  exact h.pos.not_ge (ge_of_tendsto ht
    ((eventually_ge_atTop 10).mono fun d hd => h.lower U d hd))

theorem positive_family (hD : 0 < D) (hc : 0 < c) (hd : Density D c)
    (h : Meeting D) (hcomp : Comparison D M) (hg : WindowGap D) (hbad : ¬ NoPlateau) :
    ∃ (s : Schedule D) (F : Tail → FieldLaw 2) (ε : ℝ), Family s F ∧ Positive F ε := by
  obtain ⟨s,ρ,C,_,hC,hp⟩ := schedule hD hc hd h hcomp hg hbad
  obtain ⟨ε,hε,hwindow⟩ := window_lower (two_scale (patch D ρ) (triple D ρ)) hc hd hC
  obtain ⟨F,hF⟩ := family s
  refine ⟨s,F,ε,hF,hε,fun U d hd' => ?_⟩
  have ht := (Complex.continuous_re.tendsto _).comp
    (Collision.tendsto_moment (hF.limit U) [near d, near d] [far d, far d])
  refine ge_of_tendsto ht (Eventually.filter_mono U.property ?_)
  obtain ⟨N,hN⟩ := eventually_atTop.mp hwindow
  filter_upwards [hp d hd',s.grows.eventually_ge_atTop (N+d+2)] with k hk hk'
  let i := s.u k - 2 - d
  have he : i + d + 2 = s.u k := by unfold i; omega
  have hj : i + d = s.u k - 2 := by omega
  have hw := hN i (by omega) (s.b k) d (hj.symm ▸ hk) (he.symm ▸ s.window k)
  rw [he] at hw
  exact hw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return
