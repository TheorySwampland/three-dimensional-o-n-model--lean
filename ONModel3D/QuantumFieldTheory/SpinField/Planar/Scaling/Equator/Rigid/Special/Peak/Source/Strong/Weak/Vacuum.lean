module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Strong.Weak.Disturb
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Insertion.Bare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Surface.Continuous
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! At zero field the true insertions read the centered scalar pair independently of length. Continuity of the common central test identifies its endpoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong.Weak

open Filter MeasureTheory Real Set Critical NonGaussian
open Equator.Quiet.Profile.Insertion (Frame Rate Pricing PositiveSource Edge)
open Equator.Quiet.Profile.Price (Paid)
open QFTInfra.Foundation (Point)
open Stress.Fixed (Observable)
open Cloud (Route time leg)
open scoped Topology
open Cloud (compactPair)
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (cut_zero cut_one cut_mem)
open Equator.Quiet.Profile.Primitive (Control)
open QFTInfra.Foundation (radius)
open Stress.Geometry (radius_pos)
open Motion (LengthPair)
open Motion (unitField roundLog)
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {u : Ultrafilter ℕ}
    {F : ℕ → Frame} {a r x l : ℕ → ℝ} {φ : ℝ → ℝ} {H C : ℝ}

    {f g ω : Point 2 → ℝ} {y : Point 2} {M s d b σ R K J : ℝ}
    {N m : ℕ} {z : ℕ → Site}
variable {D V U v t B L ε : ℝ} {j : Site} {n : ℕ} {c : Control} {S : Frame.Shell ν ceiling c}
variable {k p q : ℕ} {η T : ℝ} {P : LengthPair}
variable {w : Point 2 → ℝ}

theorem at_zero (h : Route u F ν a r x l C φ)
    (A : Mixed.Table u ν (time F) (Reference.reading F a))
    (h₀ : ∀ᶠ i in u, (∫ σ, (F i).A σ ∂(F i).ν.toMeasure) = 0)
    (hU : ∀ x y, x ≠ y → A.H 2 ![none,none] ![x,y] = vacuum U (y-x))
    (hω : Continuous ω) (hy : y ≠ 0) : compactPair A φ 0 ω 0 y = vacuum U y := by
  let z i := Lattice.siteAt (F i) y
  have hz : Tendsto (fun i => (F i).position (z i)) u (𝓝 y) :=
    Lattice.position_limit (F := F) h.setup.top tendsto_const_nhds
  have hf : Optics.Whole 0 := by
    have he := whole (whole_size one_pos (le_refl 2) 0) (left_mem_Icc.mpr zero_le_one)
    rwa [zero_smul] at he
  refine tendsto_nhds_unique (Near.pair_limit h A hf le_rfl contDiff_const hω hz hy)
    ((Near.free_limit A h.setup hU hz hy).congr' ?_)
  filter_upwards [h₀] with i hi
  rw [show Optics.window 0 i = 0 by funext p; simp [Optics.window],
    Source.Insertion.pair_zero _ hi,Near.free,Frame.interaction,mul_comm]
  rfl

theorem central_limit (h : Route u F ν a r x l C φ)
    (A : Mixed.Table u ν (time F) (Reference.reading F a))
    (hρ : ∀ i, (F i).ρ = l i ^ 2)
    (h₀ : ∀ᶠ i in u, (∫ σ, (F i).A σ ∂(F i).ν.toMeasure) = 0)
    (hU : ∀ x y, x ≠ y → A.H 2 ![none,none] ![x,y] = vacuum U (y-x))
    (hd : d ∈ Icc 2 3) (p : Point 2) (hy : y ≠ 0) :
    Tendsto (fun T => observed A φ d T p y 0) (𝓝[>] 0) (𝓝 (vacuum U y)) := by
  have hw : Continuous (offset (logSize 1 p) 0) :=
    (log_smooth 1 p).continuous.add continuous_const
  have hc := Surface.continuous_mul h A hρ (whole_size one_pos hd.1 p)
    (fun _ => (exp_pos _).le) (smooth d 1 p) _ hw hy
  have ht := hc.continuousWithinAt (left_mem_Icc.mpr zero_le_one)
  have he : 𝓝[>] (0:ℝ) ≤ 𝓝[Icc 0 1] 0 := nhdsWithin_le_of_mem
    (mem_of_superset (Ioc_mem_nhdsGT one_pos) Ioc_subset_Icc_self)
  have hl := ht.tendsto.mono_left he
  rw [zero_smul,at_zero h A h₀ hU hw hy] at hl
  exact hl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong.Weak
end
