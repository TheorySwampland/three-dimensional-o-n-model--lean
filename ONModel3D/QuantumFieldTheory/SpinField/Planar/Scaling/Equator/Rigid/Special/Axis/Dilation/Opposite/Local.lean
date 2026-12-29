module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation.Speed
public import UniqueCFT.Analysis.Modular.Core
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Smooth local graph pairs form a complex space. Translations in time and
the derivative in time keep the class in a slightly larger double cone. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation

open UniqueCFT.Diamond.Domain UniqueCFT.Geometry.Wedge UniqueCFT.Modular
open UniqueCFT.Geometry.Pulse (time position)
open UniqueCFT.Modular.Inclusion (Ground StandardAt)
open UniqueCFT.Modular.Table (translation)
open Filter Set
open scoped Topology ComplexConjugate ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {G : Ground E} {T : Translation E} {R : ℝ → Motion E} {M N : VonNeumannAlgebra E}
    {Ω x y x' y' v w : E} {ρ σ : ℝ} {U : OneParameterUnitaryGroup E}

namespace Pair

/-- The closed graph of an algebra. -/
abbrev graph (M : VonNeumannAlgebra E) (Ω : E) : Set (E × E) := closure (vacuumPairs M Ω)

theorem add (h : (x,y) ∈ graph M Ω) (h' : (x',y') ∈ graph M Ω) : (x+x',y+y') ∈ graph M Ω := by
  refine map_mem_closure₂ (f := fun p q : E × E => p + q) continuous_add h h' ?_
  rintro _ ⟨A,hA,rfl⟩ _ ⟨B,hB,rfl⟩
  exact ⟨A+B, add_mem hA hB, by rw [star_add]; rfl⟩

theorem smul (z : ℂ) (h : (x,y) ∈ graph M Ω) : (z • x, conj z • y) ∈ graph M Ω := by
  refine map_mem_closure (f := fun p : E × E => (z • p.1, conj z • p.2)) (by fun_prop) h ?_
  rintro _ ⟨A,hA,rfl⟩
  exact ⟨z • A, M.toStarSubalgebra.smul_mem hA z, by rw [star_smul]; rfl⟩

theorem real (r : ℝ) (h : (x,y) ∈ graph M Ω) : (r • x, r • y) ∈ graph M Ω := by
  simpa only [Complex.conj_ofReal, Complex.coe_smul] using smul (r : ℂ) h

theorem swap (h : (x,y) ∈ graph M Ω) : (y,x) ∈ graph M Ω := by
  refine map_mem_closure (f := Prod.swap) continuous_swap h ?_
  rintro _ ⟨A,hA,rfl⟩
  exact ⟨star A, star_mem hA, by rw [star_star]; rfl⟩

theorem mono (hn : M ≤ N) (h : (x,y) ∈ graph M Ω) : (x,y) ∈ graph N Ω := by
  refine closure_mono ?_ h
  rintro _ ⟨A,hA,rfl⟩
  exact ⟨A, hn hA, rfl⟩

theorem graph_iff (h : Cyclic M Ω) (h' : Cyclic M.commutant Ω) :
    (x,y) ∈ graph M Ω ↔ Graph (standard h h') x y := by
  constructor
  · intro hg
    refine closure_minimal ?_ (Graph.closed (standard h h')) hg
    rintro _ ⟨A,hA,rfl⟩
    exact local_graph h h' hA
  · intro hg
    obtain ⟨A,hA,h₁,h₂⟩ := graph_approx h h' hg
    exact mem_closure_of_tendsto (h₁.prodMk_nhds h₂) (.of_forall fun n => ⟨A n, hA n, rfl⟩)

/-- The derivative of a family of pairs is a pair. -/
theorem derivative {f g : ℝ → E} (hf : HasDerivAt f v 0) (hg : HasDerivAt g w 0)
    (h : ∀ᶠ t in 𝓝 (0:ℝ), (f t, g t) ∈ graph M Ω) : (v,w) ∈ graph M Ω := by
  refine isClosed_closure.mem_of_tendsto
    (hf.tendsto_slope_zero.prodMk_nhds hg.tendsto_slope_zero) ?_
  have h₀ := h.self_of_nhds
  filter_upwards [h.filter_mono nhdsWithin_le_nhds] with t ht
  have hs := real t⁻¹ (add ht (real (-1) h₀))
  simpa only [zero_add, neg_smul, one_smul, ← sub_eq_add_neg] using hs

end Pair

section Smooth

theorem velocity_deriv (h : x ∈ U.generatorDomain) :
    HasDerivAt (fun t => U.U t x) (velocity U x) 0 := hasDerivAt_energy U h

theorem velocity_eq (h : HasDerivAt (fun t => U.U t x) v 0) : velocity U x = v :=
  (velocity_deriv (mem_generatorDomain_of_hasDerivAt U h)).unique h

theorem SmoothVector.add (h : SmoothVector U x) (h' : SmoothVector U y) :
    SmoothVector U (x+y) := by
  unfold SmoothVector
  simp only [map_add]
  exact ContDiff.add h h'

theorem SmoothVector.smul (z : ℂ) (h : SmoothVector U x) : SmoothVector U (z • x) := by
  unfold SmoothVector
  simp only [map_smul]
  exact ContDiff.const_smul z h

theorem commute_time (U : OneParameterUnitaryGroup E) (s t : ℝ) (x : E) :
    U.U s (U.U t x) = U.U t (U.U s x) := by
  rw [← ContinuousLinearMap.comp_apply, ← U.add, add_comm, U.add, ContinuousLinearMap.comp_apply]

theorem SmoothVector.shift (t : ℝ) (h : SmoothVector U x) : SmoothVector U (U.U t x) := by
  unfold SmoothVector
  simp only [commute_time U _ t]
  exact ((U.U t).restrictScalars ℝ).contDiff.comp h

theorem velocity_add (h : x ∈ U.generatorDomain) (h' : y ∈ U.generatorDomain) :
    velocity U (x+y) = velocity U x + velocity U y :=
  velocity_eq (by simpa only [map_add] using! (velocity_deriv h).add (velocity_deriv h'))

theorem velocity_smul (z : ℂ) (h : x ∈ U.generatorDomain) :
    velocity U (z • x) = z • velocity U x :=
  velocity_eq (by simpa only [map_smul] using! (velocity_deriv h).const_smul z)

theorem velocity_shift (t : ℝ) (h : x ∈ U.generatorDomain) :
    velocity U (U.U t x) = U.U t (velocity U x) := by
  refine velocity_eq ?_
  simp only [commute_time U _ t]
  exact ((U.U t).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 (velocity_deriv h)

theorem SmoothVector.iterate (n : ℕ) (h : SmoothVector U x) :
    SmoothVector U ((velocity U)^[n] x) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply']; exact ih.velocity_mem

theorem iterate_add (n : ℕ) (h : SmoothVector U x) (h' : SmoothVector U y) :
    (velocity U)^[n] (x+y) = (velocity U)^[n] x + (velocity U)^[n] y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply', ih]
    exact velocity_add (SmoothVector.iterate n h).mem (SmoothVector.iterate n h').mem

theorem iterate_smul (n : ℕ) (z : ℂ) (h : SmoothVector U x) :
    (velocity U)^[n] (z • x) = z • (velocity U)^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply', ih]
    exact velocity_smul z (SmoothVector.iterate n h).mem

theorem iterate_shift (n : ℕ) (t : ℝ) (h : SmoothVector U x) :
    (velocity U)^[n] (U.U t x) = U.U t ((velocity U)^[n] x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply', ih]
    exact velocity_shift t (SmoothVector.iterate n h).mem

end Smooth

namespace Local

theorem swap (h : Local G T ρ x y) : Local G T ρ y x := ⟨Pair.swap h.graph, h.right, h.left⟩

theorem mono (hr : ρ ≤ σ) (h : Local G T ρ x y) : Local G T σ x y :=
  ⟨Pair.mono (G.net.mono (core_mono hr)) h.graph, h.left, h.right⟩

theorem add (h : Local G T ρ x y) (h' : Local G T ρ x' y') : Local G T ρ (x+x') (y+y') :=
  ⟨Pair.add h.graph h'.graph, SmoothVector.add h.left h'.left, SmoothVector.add h.right h'.right⟩

theorem smul (z : ℂ) (h : Local G T ρ x y) : Local G T ρ (z • x) (conj z • y) :=
  ⟨Pair.smul z h.graph, SmoothVector.smul z h.left, SmoothVector.smul _ h.right⟩

theorem shift (S : Space G T R) (t : ℝ) (h : Local G T ρ x y) :
    Local G T (ρ+|t|) ((along T unit).U t x) ((along T unit).U t y) := by
  refine ⟨?_, SmoothVector.shift t h.left, SmoothVector.shift t h.right⟩
  refine map_mem_closure (f := fun p : E × E => ((along T unit).U t p.1, (along T unit).U t p.2))
    (by fun_prop) h.graph ?_
  rintro _ ⟨A,hA,rfl⟩
  refine Fits.pair S.fixed (t • unit) ?_ hA
  rw [UniqueCFT.Modular.Table.translate_eq S.covariant]
  refine G.net.mono ((core_shift ρ _).trans (core_mono (le_of_eq ?_)))
  congr 1
  have h₁ : position (t • unit) = 0 := by apply Complex.ext <;> simp [position, unit]
  have h₂ : time (t • unit) = t := by simp [time, unit]
  rw [h₁, h₂, norm_zero, zero_add]

theorem velocity (S : Space G T R) (hr : ρ < σ) (h : Local G T ρ x y) :
    Local G T σ (velocity (along T unit) x) (velocity (along T unit) y) := by
  refine ⟨Pair.derivative (velocity_deriv h.left.mem) (velocity_deriv h.right.mem) ?_,
    h.left.velocity_mem, h.right.velocity_mem⟩
  have ht : ∀ᶠ t in 𝓝 (0:ℝ), |t| < σ-ρ := by
    have hc : Continuous fun t : ℝ => |t| := continuous_abs
    exact hc.continuousAt.eventually (gt_mem_nhds (by simpa using hr))
  filter_upwards [ht] with t h'
  exact ((h.shift S t).mono (by linarith)).graph

end Local
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation
end
