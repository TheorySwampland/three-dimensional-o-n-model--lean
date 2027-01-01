module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Compare.Order
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Annulus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Pass a uniform physical test to the actual visits in an arbitrary
smaller neighborhood of the primary laws. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Compare

open Real Filter Set Metric
open Critical NonGaussian Stress.Fixed
open Final (Scene Rates series)
open Peak Peak.Curvature
open scoped Topology

open Equator.Quiet.Profile.Insertion (Frame)
open Source.Lattice (probe Window)
open Sampled (Visit)
variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
    {s : Scene hν hS hp} {O V : Set (FieldLaw 2)} {r : Rates} {K : ℝ}

abbrev Test := Frame → Window → ℝ → ℝ → ℝ → ℝ → Prop

def Deep (s : Scene hν hS hp) (O : Set (FieldLaw 2)) (r : Rates) (K : ℝ) (P : Test) :=
  ∃ N : ℝ, ∃ ξ > (0:ℝ), ∀ z, s.Valid z →
    (∀ t ∈ Icc z.L z.R, series ν S p t ∈ O) → N ≤ z.depth → z.ν ≤ ξ →
    ∀ t ∈ Icc (0:ℝ) 1, ∀ σ ∈ Icc K⁻¹ K,
      P (s.frame r z.L z.R z.j) (s.window r z.L z.R z.j)
        (s.depth z.L z.R z.j) (s.size z) t σ

theorem compact {u : Ultrafilter ℕ} {j : ℝ × ℝ} {y : ℕ → ℝ × ℝ} (hj : j ∈ domain)
    (hy : Tendsto y u (𝓝[domain] j)) :
    ∃ K ≥ (1:ℝ), ∀ᶠ i in u, (y i).1 ∈ Icc (0:ℝ) 1 ∧ (y i).2 ∈ Icc K⁻¹ K := by
  have hs := hj.2
  change 0 < j.2 at hs
  let K := max 1 (max (2/j.2) (j.2+1))
  have ha : 2/j.2 ≤ K := (le_max_left ..).trans (le_max_right ..)
  have hb : j.2+1 ≤ K := (le_max_right ..).trans (le_max_right ..)
  have hk : 1 ≤ K := le_max_left ..
  have hl : K⁻¹ < j.2 := by
    rw [inv_lt_iff_one_lt_mul₀ (zero_lt_one.trans_le hk)]
    linarith only [(div_le_iff₀ hs).mp ha]
  have hu : j.2 < K := by linarith only [hb]
  have ht := (hy.mono_right nhdsWithin_le_nhds).snd_nhds
  refine ⟨K,hk,?_⟩
  filter_upwards [hy.eventually self_mem_nhdsWithin,ht.eventually (Icc_mem_nhds hl hu)] with i hi h
  exact ⟨⟨hi.1.1.le,hi.1.2⟩,h⟩

variable {ho : IsOpen V} {hv : s.F ⊆ V} {z : ℕ → Sample} {u : Ultrafilter ℕ}
    {E : (s.narrow V ho hv).Correction} {y : ℕ → ℝ × ℝ}

def stage (s : Scene hν hS hp) (z : ℕ → Sample) (i : ℕ) :=
  s.depth (z i).L (z i).R (z i).j

def path (s : Scene hν hS hp) (r : Rates) (z : ℕ → Sample) (y : ℕ → ℝ × ℝ) (i : ℕ) :=
  Lattice.sample (s.frame r (z i).L (z i).R (z i).j) (s.window r (z i).L (z i).R (z i).j)
    (s.size (z i)) (y i).1 (y i).2

theorem Deep.visit {P : Test} (d : Deep s O r K P)
    (hO : V ⊆ O) (v : Visit (s.narrow V ho hv) E z u)
    (hy : ∀ᶠ i in u, (y i).1 ∈ Icc (0:ℝ) 1 ∧ (y i).2 ∈ Icc K⁻¹ K) :
    ∀ᶠ i in u, P (s.frame r (z i).L (z i).R (z i).j)
      (s.window r (z i).L (z i).R (z i).j) (stage s z i) (s.size (z i)) (y i).1 (y i).2 := by
  obtain ⟨N,ξ,hξ,h⟩ := d
  filter_upwards [hy,((v.depth.mono_left v.large).eventually (eventually_ge_atTop N)),
    (v.rate.mono_left v.large).eventually (gt_mem_nhds hξ)] with i hi hn hσ
  obtain ⟨hz,ht⟩ := s.narrow_valid (Final.Scene.valid (v.valid i))
  exact h _ hz (fun t h => hO (ht t h)) hn hσ.le _ hi.1 _ hi.2

theorem time (v : Visit (s.narrow V ho hv) E z u) :
    Tendsto (stage s z) u atTop := by
  have h := (tendsto_atStep v.valid v.depth).mono_left v.large
  unfold atStep at h
  rw [v.power] at h
  exact h

theorem normalize {x y a η : ℝ} (hη : 0 < η) (h : |x-y| ≤ η*a^2) :
    dist (x / a^2) (y / a^2) ≤ η := by
  by_cases ha : a = 0
  · simpa [ha] using hη.le
  rw [Real.dist_eq,← sub_div,abs_div,abs_of_pos (sq_pos_of_ne_zero ha),div_le_iff₀ (by positivity)]
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Compare
end
