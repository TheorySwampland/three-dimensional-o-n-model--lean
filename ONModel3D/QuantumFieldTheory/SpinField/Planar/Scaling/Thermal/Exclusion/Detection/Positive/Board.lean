module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Bright
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Layer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Profile

/-! Transfer the thermal vacuum limit from the signed operator to
the chosen positive kernels. The orientation of the cut may vary
with the lattice, so both strong approximation estimates are used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Function
open scoped Classical

open Selection.Threshold (Fiber)
open ContinuousLinearMap (adjoint)
open Mixing (Resolution distance reflection)
open scoped InnerProductSpace Topology

section Heat

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

def leg (b : Bool) (T : H →L[ℝ] H) (v : H) := if b then adjoint T v else T v

private theorem leg_le (b : Bool) (T A : H →L[ℝ] H) (v : H) :
    dist (leg b T v) (leg b A v) ≤
      dist (T v) (A v) + dist (adjoint T v) (adjoint A v) := by
  cases b
  · exact le_add_of_nonneg_right dist_nonneg
  · exact le_add_of_nonneg_left dist_nonneg

omit [CompleteSpace H] in
theorem heat_le {L : H →L[ℝ] H} (h : ‖L‖ ≤ 1) (u v : H) (n : ℕ) :
    dist ((L^n) u) ((L^n) v) ≤ dist u v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    change dist (L ((L^n) u)) (L ((L^n) v)) ≤ _
    refine le_trans ?_ ih
    rw [dist_eq_norm,dist_eq_norm,← map_sub]
    exact (L.le_of_opNorm_le h _).trans_eq (one_mul _)

end Heat

/-- The zero entry in the physical test table is the vacuum vector.
The one-layer matrix identity is required only on continuous
finite-rank square operators. -/
structure Board {ι : Type*} (l : Filter ι) (N : ι → ℕ) (a : ℝ) where
  H : ι → Type
  E : ι → Type
  Ω : ι → Type
  [group : ∀ i, NormedAddCommGroup (H i)]
  [inner : ∀ i, InnerProductSpace ℝ (H i)]
  [complete : ∀ i, CompleteSpace (H i)]
  [group' : ∀ i, NormedAddCommGroup (E i)]
  [inner' : ∀ i, InnerProductSpace ℝ (E i)]
  [complete' : ∀ i, CompleteSpace (E i)]
  [measurable : ∀ i, MeasurableSpace (Ω i)]
  μ : ∀ i, Measure (Ω i)
  B : ∀ i, Extension (Square.Space (size a (N i))) (H i)
  Y : ∀ i, Fiberwise (μ i) (E i)
  R : ∀ i, H i →ₗᵢ[ℝ] Lp (E i) 2 (μ i)
  v : ℕ → ∀ i, H i
  w : ∀ i, Lp (E i) 2 (μ i)
  clamp : Collar.Clamp l B Y R v w
  cyclic : ∀ k, Collar.Cyclic l w fun i => R i (v k i)
  L : ∀ i, H i →L[ℝ] H i
  rep : ∀ i, Transfer.Plane (L i)
  reverse : ι → Bool
  slit : ∀ᶠ i in l, ∀ T : Square.Map (size a (N i)),
    ∀ K : Kernel ↥(square (size a (N i))), FiniteRank K → Implements K T →
    Stiffness.Markov.given Transfer.law (Transfer.plane 1) (Square.wall T) =ᵐ[Wall.vacuum]
      Transfer.atPlane 1 ((rep i).value (L i (leg (reverse i) ((B i).act T) (v 0 i))))

attribute [instance] Board.group Board.inner Board.complete Board.group' Board.inner'
  Board.complete' Board.measurable

namespace Board

variable {ι : Type*} {l : Filter ι} {N : ι → ℕ} {a : ℝ} {P : Fiber}
  (b : Board l N a)

def energy (i : ι) (T : b.H i →L[ℝ] b.H i) (p : ℕ) :=
  ‖(b.L i ^ p) (leg (b.reverse i) T (b.v 0 i))‖

def VacuumLimit (x : Resolution P) : Prop :=
  ∀ k : ℕ, ∃ D : P.E →L[ℝ] P.E, ‖D‖ ≤ 1 ∧
    ∀ u : ι → ℕ, Tendsto (fun i => (u i : ℝ) / N i) l (𝓝 ((2:ℝ)^(k+3) * a)) →
      Tendsto (fun i => b.energy i ((b.Y i).pull (b.R i)) (u i)) l
        (𝓝 ‖D (x.state (k+3))‖)

theorem moving {T U : ∀ i, b.H i →L[ℝ] b.H i}
    (h₁ : Tendsto (fun i => dist (T i (b.v 0 i)) (U i (b.v 0 i))) l (𝓝 0))
    (h₂ : Tendsto (fun i => dist (adjoint (T i) (b.v 0 i)) (adjoint (U i) (b.v 0 i))) l (𝓝 0))
    {u : ι → ℕ} {r : ℝ} (ht : Tendsto (fun i => b.energy i (U i) (u i)) l (𝓝 r)) :
    Tendsto (fun i => b.energy i (T i) (u i)) l (𝓝 r) := by
  have hz := h₁.add h₂
  rw [add_zero] at hz
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hz.eventually_lt_const (half_pos hε),
    Metric.tendsto_nhds.mp ht _ (half_pos hε)] with i hi hi'
  have hs : dist (b.energy i (T i) (u i)) (b.energy i (U i) (u i)) < ε / 2 := by
    unfold energy
    rw [Real.dist_eq]
    refine (abs_norm_sub_norm_le ..).trans_lt ?_
    rw [← dist_eq_norm]
    exact (heat_le (b.rep i).contraction _ _ _).trans_lt ((leg_le ..).trans_lt hi)
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add hs hi').trans_eq (add_halves ε))

def Records (l : Filter ι) (N : ι → ℕ) (a : ℝ) (x : Resolution P)
    (K : ∀ i, Kernel ↥(square (size a (N i)))) (M : ℝ) : Prop :=
  (∀ᶠ i in l, (K i).Bound M ∧ FiniteRank (K i)) ∧
  ∀ k : ℕ, ∃ D : P.E →L[ℝ] P.E, ‖D‖ ≤ 1 ∧
    Tendsto (fun i => reflection (read _ (K i)) (read _ (K i))
      (distance (radius a (N i)) k)) l (𝓝 (‖D (x.state (k+3))‖^2))

theorem realize (hn : Tendsto N l atTop) (ha : 0 < a) {x : Resolution P}
    (ht : b.VacuumLimit x) :
    ∃ (K : ∀ i, Kernel ↥(square (size a (N i)))), Records l N a x K 1 := by
  have hs := size_large ha hn
  obtain ⟨K,T,hk,hv⟩ := b.clamp.realize hs b.cyclic
  refine ⟨K,hk.mono (fun _ hi => ⟨hi.2.2.2,hi.1⟩),fun k => ?_⟩
  obtain ⟨D,hD,hth⟩ := ht k
  let u := fun i => distance (radius a (N i)) k
  have hp := hth u (scale_limit hn ha k)
  have he := b.moving (T := fun i => (b.B i).act (T i))
    (U := fun i => (b.Y i).pull (b.R i)) (hv 0).1 (hv 0).2 hp
  refine ⟨D,hD,(he.pow 2).congr' ?_⟩
  filter_upwards [hk,b.slit,hs.eventually_ge_atTop 1] with i hi hbl hsi
  have hu : 2 * size a (N i) < u i := by
    have h := Mixing.distance_le (radius a (N i)) k
    unfold radius at h
    unfold u radius
    omega
  exact (Layer.pairing (b.rep i) hi.2.1 (hbl (T i) (K i) hi.1 hi.2.1) (show 1 ≤ u i by omega)).symm

end Board
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive
end
