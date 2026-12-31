module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Orbit.Input
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Orbit.Ratio
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Orbit.Start
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-! A fixed outer reference on the same rows and levels used by the
peak. Its local ratio law is obtained after taking a primary limit,
so the first dimension may vary between subsequences. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Orbit

open Filter QuantumFieldTheory.SpinField Critical Planar.Scaling Planar.Scaling.Thermal
open NonGaussian (betaChi)
open Equator.Rigid.Special (primaryLaws)
open Uniqueness (Realizes)
open Dose.Recovery (candidate)
open Bond (State)
open Projection (mesh rebase)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    {N i k t J : ℕ → ℕ} {ρ c C : ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : f ≠ 0)
    (hN : ∀ j, 0 < N j) (hLate : Tendsto N atTop atTop)
    (hρ : 11/4 < ρ) (hr : ρ ≤ 95/32)

include hν hS hf hLate hρ hr

/-- Both dyadic directions on any sequence realizing the given law. -/
theorem profile_ratios (hi : Tendsto i atTop atTop)
    (ht : Tendsto (fun a => k a - t a) atTop atTop)
    (hc : 0 < c) (hC : 0 < C)
    (hh : ∀ᶠ a in atTop, History (profile ν hS f hN (i a) (t a)) (t a+1) (k a)
      ((2:ℝ)^ρ) c C)
    (hQ : Q ∈ primaryLaws ν S f)
    (h : Realizes ν S f (mesh (N ∘ i) k) Q) :
    Ratios (fun a => profile ν hS f hN (i a) (t a)) k ((2:ℝ)^(candidate f Q)) := by
  have hk : Tendsto k atTop atTop := tendsto_atTop_mono (fun _ => Nat.sub_le ..) ht
  have hp : 0 < ρ := (by norm_num : (0:ℝ) < 11/4).trans hρ
  have hn (a : ℕ) : 0 < 2^(t a) * N (i a) := Nat.mul_pos (by positivity) (hN (i a))
  refine dyadic_ratios (ν := ν) (N := N ∘ i)
    (X := fun a => window ν hS f (hn a)) hk ?_
  exact positive_ratio hν hS hf hQ h hp (hr.trans_lt (by norm_num))
    (X := fun a => window ν hS f (hn a)) (s := rebase (N ∘ i) t) (fun _ hx =>
      window_input hν hS hf hN hLate hp.le hr hc hC
        (hi.mono_left hx) (ht.mono_left hx) (hh.filter_mono hx))
    (fun a => window_scalar ν hS f (hn a)) (fun a => window_mean ν hS f (hn a))
    (fun a => window_positive ν hS f (hn a))

/-- A prescribed primary limit determines the ratios on the entire
sequence. The mesh need not increase strictly. -/
theorem profile_limit (hi : Tendsto i atTop atTop)
    (ht : Tendsto (fun a => k a - t a) atTop atTop)
    (hc : 0 < c) (hC : 0 < C)
    (hh : ∀ᶠ a in atTop, History (profile ν hS f hN (i a) (t a)) (t a+1) (k a)
      ((2:ℝ)^ρ) c C)
    (hQ : Q ∈ primaryLaws ν S f)
    (hl : Tendsto (fun a => mesh_law ν S f N hN (i a) (k a)) atTop (𝓝 Q)) :
    Ratios (fun a => profile ν hS f hN (i a) (t a)) k ((2:ℝ)^(candidate f Q)) := by
  have sub (v : ℕ → ℕ) (hv : Tendsto v atTop atTop) :
      ∃ w : ℕ → ℕ, Ratios (fun a => profile ν hS f hN (i (v (w a))) (t (v (w a))))
        (k ∘ v ∘ w) ((2:ℝ)^(candidate f Q)) := by
    have hu := Projection.mesh_late ((hLate.comp hi).comp hv) (k ∘ v)
    have hp (a : ℕ) : 0 < mesh ((N ∘ i) ∘ v) (k ∘ v) a :=
      Nat.mul_pos (by positivity) (hN (i (v a)))
    obtain ⟨w,hw,h⟩ := realize_subseq hν hS hf hp hu (hl.comp hv)
    have hs := hv.comp hw.tendsto_atTop
    exact ⟨w,profile_ratios hν hS hf hN hLate hρ hr (hi.comp hs)
      (t := t ∘ v ∘ w) (k := k ∘ v ∘ w) (ht.comp hs) hc hC (hs.eventually hh) hQ h⟩
  constructor
  · intro m
    refine tendsto_of_subseq_tendsto fun v hv => ?_
    obtain ⟨w,h⟩ := sub v hv
    exact ⟨w,h.1 m⟩
  intro m
  refine tendsto_of_subseq_tendsto fun v hv => ?_
  obtain ⟨w,h⟩ := sub v hv
  exact ⟨w,h.2 m⟩

theorem ratios_at :
    RatiosAt (profile ν hS f hN) (mesh_law ν S f N hN) (primaryLaws ν S f)
      ((2:ℝ)^ρ) := by
  intro i t k hi ht c C hc hC hh Q hQ hl
  obtain ⟨_,he,_⟩ := Primary.standard hν hS hf hQ
  exact ⟨id,(2:ℝ)^(candidate f Q),strictMono_id,Real.rpow_pos_of_pos zero_lt_two _,
    Real.rpow_lt_rpow_of_exponent_lt one_lt_two (he.trans hρ),
    profile_limit hν hS hf hN hLate hρ hr hi ht hc hC (hh.mono fun _ ha => ha.2) hQ hl⟩

theorem ratio_law (ha : Approaches (mesh_law ν S f N hN) J (primaryLaws ν S f)) :
    RatioLaw (profile ν hS f hN) J ((2:ℝ)^ρ) :=
  (ratios_at hν hS hf hN hLate hρ hr).law ha

theorem reference_window (hJ : Tendsto J atTop atTop)
    (ha : Approaches (mesh_law ν S f N hN) J (primaryLaws ν S f)) :
    ∃ c C : ℝ, ∀ᶠ t in atTop,
      Reference (fun j => profile ν hS f hN j t) J (t+1) ((2:ℝ)^ρ) c C := by
  obtain ⟨W,_,hw⟩ := profile_cap hν hS hf hN
  exact reference_at (Real.one_lt_rpow one_lt_two ((by norm_num : (0:ℝ) < 11/4).trans hρ))
    (W := W) (fun j t => hw j t 0) (profile_anti ν hS f hN) hJ ha
    (start_at hν hS hf hN hLate hρ) (ratios_at hν hS hf hN hLate hρ hr)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Orbit
