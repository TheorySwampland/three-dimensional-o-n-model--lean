module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Lattice.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Diagonal.Trajectory
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Take the lattice limit at a fixed smooth probe before removing
that probe. Both the trajectory and the logarithmic variation
approach one common, integrable diagonal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Lattice

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Profile.Insertion (Frame)
open Critical Motion
open scoped Topology

open Diagonal (Kernel Representation trajectory trajectory_limit annular_limit)

variable {u : Ultrafilter ℕ} {q : ℕ → ℝ → ℝ → ℝ} {P : LengthPair} {d : ℝ}
    {F : ℕ → Frame} {w : ℕ → Window} {a : ℕ → ℝ}

def Compared (u : Ultrafilter ℕ) (q : ℕ → ℝ → ℝ → ℝ) (F : ℕ → Frame)
    (w : ℕ → Window) (a : ℕ → ℝ) : Prop :=
  ∀ z ∈ domain, ∀ y : ℕ → ℝ × ℝ, Tendsto y u (𝓝[domain] z) → ∀ δ > 0,
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ n in (atTop : Filter ℝ), ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ᶠ i in u,
      dist (q i (y i).1 (y i).2) (sample (F i) (w i) (a i) (y i).1 (y i).2 ε n h) < δ

def Tested (u : Ultrafilter ℕ) (P : LengthPair) (F : ℕ → Frame)
    (w : ℕ → Window) (a : ℕ → ℝ) : Prop :=
  ∀ z ∈ domain, ∀ y : ℕ → ℝ × ℝ, Tendsto y u (𝓝[domain] z) → ∀ ε > 0,
    ∀ n : ℝ, ∀ᶠ h in 𝓝[>] (0 : ℝ),
      Tendsto (fun i => sample (F i) (w i) (a i) (y i).1 (y i).2 ε n h) u
        (𝓝 (trajectory P z.1 z.2 ε n h))

theorem Compared.matches (hc : Compared u q F w a) (ht : Tested u P F w a) (hd : d ≠ 0)
    (hm : ∀ z ∈ domain, ∀ v ∈ Icc (0 : ℝ) 1, ∀ x,
      Carries P (mapped z.1 z.2 x v) (multiplier z.1 z.2 x v))
    (hr : ∀ s > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ (K : Kernel) (m : Point 2 → ℝ) (C : ℝ),
      Representation (unitField P d) d (s ^ (-(d/2))) ε C K m) :
    Cap.Matches u q (unitField P d) d := by
  intro z hz y hy δ hδ
  have h₄ : 0 < δ / 4 := by positivity
  filter_upwards [hc z hz y hy _ h₄, hr _ hz.2, self_mem_nhdsWithin] with ε he hr' hε
  obtain ⟨K, m, C, h⟩ := hr'
  filter_upwards [he] with n hn
  have hh := trajectory_limit hd hz.2 (hm z hz) h n
  obtain ⟨v, hv, hw, hs⟩ :=
    (hn.and ((ht z hz y hy ε hε n).and (Metric.tendsto_nhds.mp hh _ h₄))).exists
  filter_upwards [Metric.tendsto_nhds.mp (annular_limit h n) _ h₄] with ρ hρ
  filter_upwards [hv, Metric.tendsto_nhds.mp hw _ h₄] with i hi hi'
  have hf := (dist_triangle _ _ _).trans_lt (add_lt_add hi hi')
  have hg := (dist_triangle _ _ _).trans_lt (add_lt_add hs ((dist_comm _ _).trans_lt hρ))
  exact ((dist_triangle _ _ _).trans_lt (add_lt_add hf hg)).trans_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Lattice
end
