module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Edge.Slit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Glue a moving graph to an arbitrary exterior on the other half-axis. Taking interiors allows either convention on a step boundary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Edge

open Filter Metric Set
open Complex (I)
open UniqueCFT.Geometry.Pulse (above)
open scoped ComplexConjugate Topology ENNReal
open Corner Corner.Thin
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Sweep (PlanarMap PlanarRigid)
open UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open UniqueCFT.Geometry.Wedge (conjugate conjugate_mul)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {P Q Z : Set ℂ} {C c h : ℝ}

variable {u l b : ℝ} {f g : ℝ → ℝ} {z : ℂ}

def rear (u : ℝ) := {z : ℂ | z.re ≤ 0 ∧ |z.im| ≤ u*|z.re|}

def raw (P : Set ℂ) (f : ℝ → ℝ) :=
  {z : ℂ | (z.re ≤ 0 ∧ z ∈ P) ∨ (0 < z.re ∧ f z.re < z.im)}

def front (P : Set ℂ) (f : ℝ → ℝ) := interior (raw P f)

structure Exterior (P Z : Set ℂ) (u : ℝ) : Prop where
  pos : 0 < u
  test : IsOpen Z
  probe : Z ⊆ rear u
  apart : Disjoint P Z
  fixed : ∀ z : ℂ, z.re ≤ 0 → u*|z.re| < |z.im| → (z ∈ P ↔ 0 < z.im)

theorem Exterior.separate (d : Exterior P Z u) (f : ℝ → ℝ) : Disjoint (front P f) Z := by
  refine disjoint_left.mpr fun z hz hy => ?_
  rcases (show z ∈ raw P f from interior_subset hz) with h|h
  · exact disjoint_left.mp d.apart h.2 hy
  exact h.1.not_ge (d.probe hy).1

theorem front_anti (h : f ≤ g) : front P g ⊆ front P f := by
  refine interior_mono fun z hz => ?_
  rcases hz with h'|h'
  · exact Or.inl h'
  exact Or.inr ⟨h'.1,(h _).trans_lt h'.2⟩

theorem front_eq (h : f =ᶠ[𝓝 z.re] g) :
    z ∈ front P f ↔ z ∈ front P g := by
  have he : Filter.EventuallyEqSet (𝓝 z) (raw P f) (raw P g) := by
    filter_upwards [(Complex.continuous_re.tendsto z).eventually h] with w hw
    simp only [raw,Set.mem_ofPred_eq,hw]
  rw [front,front,mem_interior_iff_mem_nhds,mem_interior_iff_mem_nhds]
  exact eventually_congr he

theorem front_const (hp : 0 < z.re) (h : f =ᶠ[𝓝 z.re] fun _ => b) :
    z ∈ front P f ↔ b < z.im := by
  rw [front_eq h]
  constructor
  · intro hz
    rcases (show z ∈ raw P (fun _ => b) from interior_subset hz) with h|h
    · exact (hp.not_ge h.1).elim
    exact h.2
  intro hb
  rw [front,mem_interior_iff_mem_nhds]
  filter_upwards [Complex.continuous_re.continuousAt.eventually (lt_mem_nhds hp),
    Complex.continuous_im.continuousAt.eventually (lt_mem_nhds hb)] with w hw hw'
  exact Or.inr ⟨hw,hw'⟩

def Priced (u : ℝ) (f : ℝ → ℝ) := ∀ x, |f x| ≤ 8*u*|x|

theorem Exterior.high (d : Exterior P Z u) (hf : Priced u f)
    (hz : 8*u*|z.re| < z.im) : z ∈ front P f := by
  rw [front,mem_interior_iff_mem_nhds]
  have h : Continuous (fun z : ℂ => 8*u*|z.re|) := by fun_prop
  filter_upwards [(h.continuousAt.eventually_lt Complex.continuous_im.continuousAt hz)] with w hw
  by_cases he : 0 < w.re
  · exact Or.inr ⟨he,((le_abs_self _).trans (hf w.re)).trans_lt hw⟩
  have hu := mul_nonneg d.pos.le (abs_nonneg w.re)
  exact Or.inl ⟨not_lt.mp he,(d.fixed w (not_lt.mp he)
    (by linarith only [hw,hu,le_abs_self w.im])).mpr (by linarith only [hw,hu])⟩

theorem Exterior.low (d : Exterior P Z u) (hf : Priced u f)
    (hz : z.im < -(8*u*|z.re|)) : z ∉ front P f := by
  intro h
  rcases (show z ∈ raw P f from interior_subset h) with h|h
  · have hu := mul_nonneg d.pos.le (abs_nonneg z.re)
    have hh := (d.fixed z h.1 (by linarith only [hz,hu,neg_le_abs z.im])).mp h.2
    linarith only [hz,hu,hh]
  linarith only [h.2,hz,(abs_le.mp (hf z.re)).1]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Edge
end
