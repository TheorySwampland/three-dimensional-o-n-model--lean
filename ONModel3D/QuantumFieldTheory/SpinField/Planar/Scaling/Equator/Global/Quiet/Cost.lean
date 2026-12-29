module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Truncation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Tip.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Turn
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Junction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Tip.Definition
import Mathlib.Tactic.Linarith

/-! Use the same fixed pair of shoulders at the shortest and longest
histories. The subtraction eliminates both reference pressures. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet

open Filter MeasureTheory Real Set
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Geometry (Observed angleWidth angleWidth_pos)
open Loop.Probe

def pointRim (S : Finset Sweep.Site → ℝ) (u a R r : ℝ) :=
  16*((R+r)*r) * (angleWidth * rim S (R+r) r a u)

variable {S : Finset Sweep.Site → ℝ} {ρ : ProbabilityMeasure ℝ} {t : ℕ → ℝ}
    {m : Shoulder.Form} {M T p a : ℝ} {n : ℕ}

theorem rims (hs : StripEntropy S M)
    (hρ : ∀ᵐ κ ∂ρ.toMeasure, κ ∈ Ioo (1/2:ℝ) 2) (ha : a ∈ Icc 0 (π/2))
    (T s : ℝ) (n j : ℕ) :
    test ρ T n s (fun R r => edges S R r a j) ≤
      test ρ T n s (pointRim S (π/2) a) -
        test ρ T n s (pointRim S (Loop.arc (j+5)) a) := by
  have hR := observed_inner hρ T s
  have hr := observed_scale ρ T s
  have hd := hR.add hr
  have hobs (u : ℝ) :
      Observed (product ρ T) (fun z => pointRim S u a (inner s z) (scale s z)) :=
    ((Observed.const _ 16).mul (hd.mul hr)).mul ((Observed.const _ angleWidth).mul
      (rim_observed hs hd.measurable hr.measurable measurable_const ha.2))
  unfold test
  rw [← mean_sub (hobs (π/2)) (hobs (Loop.arc (j+5)))]
  refine mean_mono (edges_observed hs hR hr ha.2 j) ((hobs _).sub (hobs _)) ?_ n
  filter_upwards [gap hρ T s] with z hz
  simp only [pointRim,edges,← mul_sub]
  exact mul_le_mul_of_nonneg_left (Tip.extreme (rim_mono hz hs ha) (by omega))
    (mul_nonneg (by norm_num) (mul_pos hz.large hz.pos).le)

/-- The common two-shoulder measurement, in the normalization of
the two endpoint arcs in the loop identity. -/
def shoulders (S : Finset Sweep.Site → ℝ) (b a R r : ℝ) :=
  2*π*((R+r)/r) * (Loop.Time.Fixed.inner S r R b a +
    Loop.Time.Fixed.outer S r (R+2*r) b a)

theorem costs (hs : StripEntropy S M) (he : ExteriorMonotone S)
    (hT : 0 ≤ T) (hp : 0 < p) (hn : Shoulder.Estimate S m p)
    (hρ : ∀ᵐ κ ∂ρ.toMeasure, κ ∈ Ioo (1/2:ℝ) 2)
    (h : ∀ a > (0:ℝ), ∀ ε > (0:ℝ), ∀ᶠ w in 𝓝[>] (0:ℝ),
      ∀ᶠ i in atTop, Turn.reading S T a w (t i) ≤ ε)
    (hx : ∀ u ∈ Ioc (0:ℝ) (π/2), ∀ᶠ b in 𝓝[>] (0:ℝ), ∃ C : ℝ,
      ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ᶠ i in atTop,
        |test ρ T n (t i) (pointRim S u a) - test ρ T n (t i) (shoulders S b a)| ≤ C*a) :
    Costs S ρ t T n := by
  constructor
  · filter_upwards [Ioc_mem_nhdsGT (half_pos pi_pos)] with a ha ε hε
    obtain ⟨j,hj⟩ := turn hs he hT hp hn hρ h a ha.1 ha.2 ε hε
    exact ⟨j,hj.mono fun _ hi => hi n⟩
  intro j
  have hu : Loop.arc (j+5) ∈ Ioc 0 (π/2) :=
    ⟨Loop.Lattice.angle_pos (by omega),(Tip.arc_mem (by omega : 0 < j+5)).2⟩
  obtain ⟨b,⟨C,hC⟩,D,hD⟩ := ((hx (π/2) ⟨half_pos pi_pos,le_rfl⟩).and
    (hx (Loop.arc (j+5)) hu)).exists
  refine ⟨C+D,?_⟩
  filter_upwards [Ioc_mem_nhdsGT (half_pos pi_pos),hC,hD] with a ha h₁ h₂
  filter_upwards [h₁,h₂] with i hi hj
  refine (rims hs hρ ⟨ha.1.le,ha.2⟩ T (t i) n j).trans ?_
  linarith only [(abs_le.mp hi).2,(abs_le.mp hj).1]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet
end
