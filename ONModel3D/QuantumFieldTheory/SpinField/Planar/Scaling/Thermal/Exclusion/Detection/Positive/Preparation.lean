module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Energy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Preparation

/-! An actual integer-plane source for each lattice and each width.
The near and far kernels may represent conjugate charges. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Stress.Fixed (prediction IsBoundedObservable)
open Stress.Fixed.Shell (mirror mirror_nonneg Transfers)
open NonGaussian (betaChi)
open Wall (Observable)
open Mixing (factor distance factor_pos cast_distance distance_le)
open scoped Topology

open Selection.Threshold (Fiber)
open Delete

variable {ι κ : Type*} {l : Filter ι} {m : Filter κ} {N : ι → ℕ} {a : κ → ℝ}
  {P : Fiber} {χ ψ : P.Charge} {M : ℝ}

/-- The observed square grows with the number of sites per physical unit. -/
abbrev Family (N : ι → ℕ) (a : κ → ℝ) :=
  (j : κ) → (i : ι) → Kernel ↥(square (size (a j) (N i)))

def sample (K : Family N a) (j : κ) (i : ι) : Observable := read _ (K j i)

theorem sample_nonneg (K : Family N a) (j : κ) (i : ι) (σ : SpinConfiguration 2) :
    0 ≤ sample K j i σ := read_nonneg ..

/-- The same operator bound controls the reading on every lattice and
the initial radial states at every sufficiently small physical width. -/
structure Preparation (P : Fiber) (χ : P.Charge) (l : Filter ι) (m : Filter κ)
    (N : ι → ℕ) (a : κ → ℝ) (K : Family N a) (M : ℝ) : Prop where
  control : ∀ᶠ j in m, ∀ᶠ i in l, (K j i).Bound M
  radial : ∀ᶠ j in m, Expansion P χ l N (sample K j) (a j) M

def constant (d M : ℝ) := max M (2^d * M + 1)

theorem constant_pos (d : ℝ) (hM : 0 ≤ M) : 0 < constant d M :=
  lt_max_of_lt_right (by positivity)

variable {K J : Family N a}

theorem Preparation.window (h : Preparation P χ l m N a K M) (hn : Tendsto N l atTop)
    (ha : ∀ᶠ j in m, 0 < a j) :
    ∀ᶠ j in m, Window l N (sample K j) (a j) (P.bottom χ) (constant (P.bottom χ) M) := by
  filter_upwards [ha,h.control,h.radial] with j hj hc hr
  constructor
  · filter_upwards [hc,(size_large hj hn).eventually (eventually_ge_atTop 1)] with i hi hsize
    exact ⟨read_depends hsize _,(first hsize hi).trans (le_max_left ..)⟩
  · exact fun k => (hr.decay k).mono fun i hi => hi.trans (le_max_right ..)

theorem Preparation.near (h : Preparation P χ l m N a K M) (ht : Current.BoundedTwist)
    (hd : 0 ≤ P.bottom χ) (hM : 0 ≤ M) (hn : Tendsto N l atTop)
    (ha : Tendsto a m (𝓝 0)) (hp : ∀ᶠ j in m, 0 < a j)
    {Q : ℝ × κ × ι → Wall.Pair} (hr : Represents l m a (P.bottom χ) (sample K) Q) :
    Exterior.Near (Exterior.limits l m) (fun z => N z.2.2) Q (P.bottom χ) :=
  Positive.near ht hd (constant_pos _ hM) hn ha (hp.and (h.window hn hp)) hr

theorem pair (h : Preparation P χ l m N a K M) (h' : Preparation P ψ l m N a J M)
    (he : P.bottom ψ = P.bottom χ) (q : Fin 3) (ht : Current.BoundedTwist)
    (hd : 0 ≤ P.bottom χ) (hM : 0 ≤ M) (hn : Tendsto N l atTop)
    (ha : Tendsto a m (𝓝 0)) (hp : ∀ᶠ j in m, 0 < a j) :
    ∃ Q : ℝ × κ × ι → Wall.Pair,
      Represents l m a (P.bottom χ) (sample K) Q ∧
      Exterior.Represents l m (Exterior.translated q N a (P.bottom χ) (sample J)) (P.bottom χ) Q ∧
      Exterior.Near (Exterior.limits l m) (fun z => N z.2.2) Q (P.bottom χ) ∧
      Exterior.Far (Exterior.limits l m) (fun z => N z.2.2) Q := by
  refine Exterior.preparations q ht hd (constant_pos (P.bottom χ) hM) hn ha ?_
  have hh := h'.window hn hp
  rw [he] at hh
  filter_upwards [hp,h.window hn hp,hh] with j hj h₁ h₂
  exact ⟨hj,h₁,h₂,.of_forall fun i => ⟨sample_nonneg K j i, sample_nonneg J j i⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive
end
