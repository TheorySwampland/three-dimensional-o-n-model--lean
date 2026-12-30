module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Lattice.Moving
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Lattice.Comparison

/-! The tested lattice moment converges on a fixed pair of
compact boxes. The time variable may move up to both endpoints
of its whole integration interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Lattice

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile.Insertion (Frame)
open Critical Motion
open scoped Topology

open Diagonal (duration trajectory)

def localIntegral (K L : Set (Point 2)) (f : Coordinates → ℝ) :=
  ∫ r, ∫ x in K, ∫ y in L, f ((r, x), y) ∂volume ∂volume ∂duration

theorem time_restrict : duration.restrict (Icc 0 1) = duration := by
  rw [duration, Measure.restrict_restrict measurableSet_Icc,
    inter_eq_right.mpr Ioc_subset_Icc_self]

theorem local_univ (f : Coordinates → ℝ) :
    localIntegral univ univ f = ∫ r, ∫ x, ∫ y, f ((r, x), y) ∂volume ∂volume ∂duration := by
  simp [localIntegral]

theorem sample_as_integral {w : Window} (hw : 0 < w.L) (F : Frame)
    (a t s ε n h : ℝ) :
    sample F w a t s ε n h = localIntegral univ univ (body F w a t s ε n h) := by
  rw [local_univ, sample_body hw]
  rfl

theorem trajectory_as_integral (P : LengthPair) (t s ε n h : ℝ) :
    trajectory P t s ε n h = localIntegral univ univ (continuum P t s ε n h) := by
  rw [local_univ, trajectory]
  simp only [continuum, outer, physicalMoment, ideal, weighted, integral_const_mul, mul_assoc]

variable {u : Ultrafilter ℕ} {P : LengthPair} {F : ℕ → Frame} {w : ℕ → Window}
    {a τ σ : ℕ → ℝ} {t s ε n h : ℝ} {K L : Set (Point 2)}

theorem Separated.local_limit (hd : Separated u P F w a τ σ t s h) (hF : Prepared u F w)
    (hu : (u : Filter ℕ) ≤ atTop) (ht : Tendsto τ u (𝓝 t)) (hs : Tendsto σ u (𝓝 s))
    (hp : 0 < s) (hε : 0 < ε) (H : WindowBound n) (hh : 0 < h) (hh' : h < H.δ)
    (hK : IsCompact K) (hL : IsCompact L) :
    Tendsto (fun i => localIntegral K L (body (F i) (w i) (a i) (τ i) (σ i) ε n h)) u
      (𝓝 (localIntegral K L (continuum P t s ε n h))) := by
  have hm := hF.measured hs hp H hh hh'.le a τ ε
  have hf := hd.varying hF ht hs hp hε H hh' K L
  have h₁ := hf.integrate (μ := volume) hu hL hm
  have hm₁ := Varying.measured (μ := volume) hm L
  have h₂ := h₁.integrate (μ := volume) hu hK hm₁
  have hm₂ := Varying.measured (μ := volume) hm₁ K
  have h₃ := h₂.integral (μ := duration) hu isCompact_Icc
    (hm₂.mono fun _ hi => hi.aestronglyMeasurable)
  rw [time_restrict] at h₃
  exact h₃


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Lattice
end
