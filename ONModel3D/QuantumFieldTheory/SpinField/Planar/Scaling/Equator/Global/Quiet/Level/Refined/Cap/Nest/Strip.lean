module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Nest.Drop
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Scalar quarter-strip testing passes from the cyclic orbit to
arbitrary vectors on both boundary lines. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Nest

open UniqueCFT.Modular
open Cap.Row (self)
open scoped Topology Real InnerProductSpace

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {B D : VonNeumannAlgebra H} {Ω x a z : H} {Y : H →L[ℂ] H} {K : Submodule ℂ H}
    {u : Cyclic B Ω} {v : Cyclic B.commutant Ω} {r : Cyclic D Ω} {t : Cyclic D.commutant Ω}

open Filter Set
open Cap.Twist (Trace Approximation orbit traced)
open UniqueCFT.Geometry.Wedge (mem_conjugate)

theorem approximation {S : StandardSubspace H} {X : ℕ → H} (z : H)
    (ht : Tendsto X atTop (𝓝 x)) :
    Approximation (fun j => Twist.orbit S z (X j)) (Twist.orbit S z x) := by
  obtain ⟨C,hC⟩ := ht.norm.bddAbove_range
  have hc : 0 ≤ C := (norm_nonneg _).trans (hC ⟨0,rfl⟩)
  refine ⟨fun j => continuous_const.inner (motion_continuous S _),
    continuous_const.inner (motion_continuous S _),⟨‖z‖*C,by positivity,fun j s => ?_⟩,fun s => ?_⟩
  · refine (norm_inner_le_norm ..).trans ?_
    have hn : ‖motion S s (X j)‖ ≤ C := ((unitary S s).norm_map _).trans_le (hC ⟨j,rfl⟩)
    refine (mul_le_mul_of_nonneg_left hn (norm_nonneg _)).trans ?_
    exact (le_mul_of_one_le_right (by positivity : 0 ≤ ‖z‖*C)
      (le_add_of_nonneg_right (abs_nonneg s))).trans
        ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  exact tendsto_const_nhds.inner (((unitary S s).continuous.tendsto _).comp ht)

def Bridge (r : Cyclic D Ω) (t : Cyclic D.commutant Ω) (z a : H) :=
  ∀ Y ∈ D, ⟪z,Quarter.test r t Y (π/2)⟫_ℂ = ⟪a,star Y Ω⟫_ℂ

local notation "S₀" => standard r t

theorem Bridge.trace (h : Bridge r t z a) (hy : Y ∈ D) :
    ∃ F, Trace F (π/2) (Twist.orbit S₀ z (star Y Ω)) (Twist.orbit S₀ a (star Y Ω)) := by
  have he : Twist.orbit S₀ z (Quarter.test r t Y (π/2)) = Twist.orbit S₀ a (star Y Ω) := by
    funext s
    let V := unitary S₀ s
    have hv : V.conjStarAlgEquiv Y ∈ D := by
      have hm : V.conjStarAlgEquiv Y ∈ UniqueCFT.Geometry.Wedge.conjugate V D :=
        mem_conjugate.mpr (by rw [V.conjStarAlgEquiv.symm_apply_apply]; exact hy)
      rwa [show UniqueCFT.Geometry.Wedge.conjugate V D = D from automorphism r t s] at hm
    have hu : V Ω = Ω := unitary_vacuum r t s
    change ⟪z,V _⟫_ℂ = ⟪a,V _⟫_ℂ
    rw [Scalar.test_move r t r t (automorphism r t s) hu hy,h _ hv,← map_star]
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,V.symm_apply_eq.mpr hu.symm]
  rw [← he]
  exact traced z (half_pos Real.pi_pos) (Gap.reaches r t hy)

theorem Bridge.shift (h : Bridge r t z a) (x : H) {n : ℕ} (hn : 0 < n) (w : ℂ) :
    Twist.test (Twist.orbit S₀ a x) n w = Twist.test (Twist.orbit S₀ z x) n (w + ((π/2:ℝ):ℂ)*Complex.I) := by
  have hd : DenseRange (fun Y : D.toStarSubalgebra => Y.val Ω) := r
  obtain ⟨X,hX,ht⟩ := mem_closure_iff_seq_limit.mp (hd x)
  have hh (j : ℕ) : ∃ F, Trace F (π/2) (Twist.orbit S₀ z (X j)) (Twist.orbit S₀ a (X j)) := by
    obtain ⟨Y,hY⟩ := hX j
    rw [← hY]
    simpa only [star_star] using h.trace (star_mem (show Y.val ∈ D from Y.property))
  exact (approximation z ht).shift (approximation a ht) hh hn w

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Nest
end
