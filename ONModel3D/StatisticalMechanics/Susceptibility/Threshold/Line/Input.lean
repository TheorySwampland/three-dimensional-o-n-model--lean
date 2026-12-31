module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Line.Extract
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Haar.Result
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Window.Result
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Orbit.Result

/-! The last-record argument for the actual outer reference. The coarse
growth of a signed combination can reach the endpoint 95/32 of finite
moment transfer. Its strict gain will be selected separately. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Line

open Filter QuantumFieldTheory.SpinField Synchronous
open Critical Planar.Scaling
open NonGaussian (betaChi)
open Equator.Rigid.Special (primaryLaws)
open Thermal.Detect (freeCube)
open Direction (moment)

variable {ν : State} {S : LatticeFamily} {f : RealTest} {N J : ℕ → ℕ}
    {ρ c C M : ℝ} {t j : ℕ}

theorem good_window (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : f ≠ 0)
    (hN : ∀ i, 0 < N i) (hLate : Tendsto N atTop atTop) (ht : t ≤ j) :
    ∃ K > (0:ℝ), ∀ᶠ i in atTop, Good ν (2^j*N i) K (Orbit.reading ν hS f hN i t) := by
  obtain ⟨K,hK,h⟩ := Window.bounds hν hS hf 128 (by decide)
  have hl : Tendsto (fun i => 2^t*N i) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_mul_of_pos_left _ (by positivity)) hLate
  refine ⟨K,hK,?_⟩
  filter_upwards [hl.eventually h,hl.eventually_ge_atTop 3] with i hi hi'
  have hs : 0 < 2^t*N i := Nat.mul_pos (by positivity) (hN i)
  have hle : 2^t*N i ≤ 2^j*N i := Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide) ht)
  rw [Orbit.reading]
  refine ⟨Orbit.window_scalar ν hS f hs,?_,
    (Orbit.window_local ν hS f hs hi').mono (Finset.coe_subset.mpr (Cut.box_subset hle)),?_⟩
  · rw [E_apply,Orbit.window_mean]
  refine (Haar.high_le betaChi (by decide) (hs.trans_le hle) (Orbit.window ν hS f hs)).trans ?_
  rw [Moment.freeCube_eq]
  exact hi hs _ _ (.inl rfl) (Cut.box_subset (by omega))

variable {i n : ℕ} {s : Rate} {A : ℝ} {V : Reading}

theorem raw_test (hν : IsFreeBoundaryState betaChi ν) (h : Moment.Control betaChi n A)
    (hA : s.M = 2*A) (hn : n ≤ 2^s.t*N i)
    (hs : Unit.Scalar V) (he : E ν V = 0)
    (hv : DependsOn V (box (2^s.t*N i) : Set Site))
    (hm : moment (freeCube betaChi (2^s.t*N i)) (128:ℕ) V ≤ 1) :
    test ν N s i (Projection.vec ν V) := by
  have hx := Haar.center_bound_of h hn (by decide : 2 ≤ 128) hv
  rw [← free_unique hν NonGaussian.Threshold.free_at_chi] at hx
  have hc : center ν V = V := by rw [center,he,zero_smul,sub_zero]
  have hM := mul_le_of_le_one_right s.bound.le hm
  rw [hA] at hM
  have hc' : centered ν V = Projection.vec ν V := by
    change read ν (center ν V) = _
    rw [hc]
    rfl
  rw [hc',hc] at hx
  rw [test,hA]
  exact ⟨hx.1.trans hM,V,rfl,hs,he,hv,hx.2.trans hM⟩

variable
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : f ≠ 0)
    (hN : ∀ i, 0 < N i) (hLate : Tendsto N atTop atTop)
    (ha : Orbit.Approaches (Orbit.mesh_law ν S f N hN) J (primaryLaws ν S f))
    (hρ : 11/4 < ρ) (hr : ρ < 95/32)
    (href : Orbit.Reference (fun i => Orbit.profile ν hS f hN i t) J (t+1) ((2:ℝ)^ρ) c C)

include hν hS hf hLate ha hρ hr href

theorem input (ht : t+1 ≤ j) (hM : 0 < M) :
    ∃ s : Rate, s.t = j ∧ s.M = M ∧ Gap.Input
      (grid ν N (fun i => Orbit.reading ν hS f hN i t)) s J (test ν N s) := by
  let q := (2:ℝ)^(95/32 - ρ)
  have hq : 1 < q := Real.one_lt_rpow one_lt_two (sub_pos.mpr hr)
  let s : Rate := ⟨(2:ℝ)^ρ,q,c,C,M,j,href.one_lt,hq,href.pos,href.cost,hM⟩
  have he : (2:ℝ)^(95/32:ℝ) = s.B*s.q := by
    change _ = (2:ℝ)^ρ * (2:ℝ)^(95/32 - ρ)
    rw [← Real.rpow_add zero_lt_two,add_comm,sub_add_cancel]
  have hρ' := (by norm_num : (0:ℝ) < 11/4).trans hρ
  obtain ⟨K,_,hu⟩ := good_window hν hS hf hN hLate (Nat.le_of_succ_le ht)
  refine ⟨s,rfl,rfl,Gap.Input.of_reference (D := Orbit.profile ν hS f hN)
    (fun _ => rfl) ht href (Orbit.ratio_law hν hS hf hN hLate hρ hr.le ha)
    (.of_forall fun _ _ h => h.1) ?_⟩
  have hp' (i) : Positive (Orbit.reading ν hS f hN i t) := by
    rw [Orbit.reading]
    exact Orbit.window_positive ν hS f _
  refine extract hν hS hf hN hLate ha (by norm_num : (0:ℝ) ≤ 95/32) le_rfl he
    hρ' (hr.trans (by norm_num)) hu (.of_forall hp') ?_
  intro i k p hp hi hk hj
  have hk' : Tendsto (fun a => k a - t) (p : Filter ℕ) atTop := by
    refine tendsto_atTop.mpr fun l => ?_
    filter_upwards [(hk.mono_left hp).eventually_ge_atTop (t+l)] with a ha'
    omega
  have hh : ∀ᶠ a in p, Orbit.History (Orbit.profile ν hS f hN (i a) t)
      (t+1) (k a) ((2:ℝ)^ρ) c C := by
    filter_upwards [(hi.mono_left hp).eventually href.controlled,
      (hk.mono_left hp).eventually_ge_atTop (t+1)] with a hi' htk
    exact hi' _ htk (hj a)
  obtain ⟨B,_,hb⟩ := Orbit.window_input (t := fun _ => t) (k := k) hν hS hf hN hLate
    hρ'.le hr.le href.pos href.cost (hi.mono_left hp) hk' hh
  exact ⟨_,B,hb⟩

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Line
