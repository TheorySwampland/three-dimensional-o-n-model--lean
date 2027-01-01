module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pole.Visit.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Pole.Cap.Limit

/-! Identify the spherical endpoint of the initial visit with the contracted cap limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pole.Visit

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Equator.Quiet.Profile
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
    {s : Scene hν hS hp}

open Peak (Sample)

variable {r : Rates} {k N : ℕ} {γ C K L R x y t : ℝ} {j : ℕ}


open Stress.Fixed.Construction.Response (mesh)
open Peak.Curvature (tendsto_scale)

theorem limit {P : FieldLaw 2} {T : ℕ → ℕ} {L R : ℕ → ℝ}
    (hP : P ∈ s.F) (hL : Tendsto L atTop atTop)
    (hO : ∀ᶠ i in atTop, ∀ t ∈ Icc (L i) (R i), series ν S p t ∈ s.O)
    (hl : Tendsto (fun i => (T i:ℝ)-L i) atTop atTop)
    (hr : Tendsto (fun i => R i-(T i:ℝ)) atTop atTop)
    (hY : Tendsto (fun i => series ν S p (T i)) atTop (𝓝 P))
    {a : ℝ} (ha : 0 < a) (k : ℕ) {x : ℕ → ℝ} (hx : Tendsto x atTop atTop) :
    Tendsto (fun i => model hν k (x i) (T i) a) atTop (𝓝 (s.initial.A.sphere P a)) := by
  have hprim := s.primary hP
  obtain ⟨hsc,hconf⟩ := hprim.2.choose_spec
  have ht : Tendsto (fun i => (T i:ℝ)) atTop atTop :=
    tendsto_atTop_mono' atTop ((hl.eventually_ge_atTop 0).mono fun _ h => sub_nonneg.mp h) hL
  have hshift : Tendsto (fun i => log (Equator.Quiet.Profile.width (T i:ℝ)) - T i)
      atTop (𝓝 0) := by
    have h := (width_exp.comp ht).log one_ne_zero
    rw [log_one] at h
    refine h.congr fun i => ?_
    simp only [Function.comp_apply]
    rw [log_div (Nat.cast_ne_zero.mpr (width_pos _).ne') (exp_pos _).ne',log_exp]
  have hlaw : Tendsto (fun i => law ν S (probeUnit ν S p)
      (mesh (Equator.Quiet.Profile.width (T i:ℝ)))) atTop (𝓝 P) := by
    refine (Rigid.Special.primary_shift hν hS hp _ ht P hprim hY _ 0 hshift).congr fun i => ?_
    rw [law_width (width_pos _),add_sub_cancel]
  have hfar : Tendsto (fun i => far (1/2*s.depth (L i) (R i) (T i)) a) atTop atTop := by
    unfold far
    exact (tendsto_exp_atTop.comp ((tendsto_scale s.initial.A.power ht hl hr).const_mul_atTop
      (by norm_num))).atTop_mul_const (exp_pos _)
  have hm := magnetic_limit hν hS hp hprim.1 hsc hconf ht hlaw ha
    (fun i => far_pos (1/2*s.depth (L i) (R i) (T i))) hfar
  have hs := s.initial.A.pointwise T L R P hP hL
    (hO.mono fun _ h u hu => (h u hu).1) hl hr hY a ha
  rw [s.initial.magnetic] at hs
  have he : s.initial.A.sphere P a = limitProfile hν hS hp P a := by
    unfold limitProfile
    rw [dite_eq_left hprim]
    exact tendsto_nhds_unique hs hm
  rw [he]
  exact Cap.limit hν hS hp hprim ht hlaw ha
    (fun i => exp_pos (rate k*x i)) (tendsto_exp_atTop.comp (hx.const_mul_atTop (rate_pos k)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Pole.Visit
end
