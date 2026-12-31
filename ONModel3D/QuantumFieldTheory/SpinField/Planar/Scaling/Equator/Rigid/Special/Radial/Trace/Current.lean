module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Trace.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Passage.Orders
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Passage.Edge
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! For smooth vectors the commutator has a bounded continuous
density. Testing its limit recovers the smeared field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Trace

open Filter Set UniqueCFT.Geometry.Wedge
open scoped Topology InnerProductSpace


variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {R : ℝ × ℂ → Motion H} {p : ℝ → H →L[ℂ] H} {κ : Type*}

open MeasureTheory Passage
open scoped BoundedContinuousFunction
variable [CompleteSpace H]
variable (g : Germ R p (Fin 3)) (hR : Shift R)
    (hT : ∀ a, 0 ≤ a → ∀ x v, p a (R x v) = R x (p a v))
    (hc : Clock (time R) p)
    (hsym : ∀ a, 0 < a → ∀ v w, ⟪p a v,w⟫_ℂ = ⟪v,p a w⟫_ℂ)
    {z v : H}

variable {N : VonNeumannAlgebra H} {X : H →L[ℂ] H}
local notation "Φ" => g.heated hR hT


def current (z : H) (X : H →L[ℂ] H) (v : H) : Passage.Current :=
  fun k x => boundary g z (X v) k x - boundary g (X.adjoint z) v k x

omit [CompleteSpace H] in
private theorem point_matrix (hR : Shift R) (z v : H) (s : ℝ) (k : Fin 3) (x : ℝ × ℂ) :
    Passage.point g z v s k x = matrix g z v k s x := by
  rw [matrix,← (R (-x)).inner_map_map z]
  unfold Passage.point
  congr 1
  exact ((congrArg (R (-x)) (hR.symm x _).symm).trans ((R (-x)).apply_symm_apply _)).symm

theorem test_limit {f : ℝ → Passage.Current} {w : Passage.Current}
    (h : Fin 3 → Test) (hf : ∀ s k, Continuous (f s k))
    (hl : ∀ k x, Tendsto (fun s => f s k x) (𝓝[>] 0) (𝓝 (w k x)))
    (hb : ∀ k, ∃ C : ℝ, ∀ᶠ s in 𝓝[>] 0, ∀ x, ‖f s k x‖ ≤ C) :
    Tendsto (fun s => test h (f s)) (𝓝[>] 0) (𝓝 (test h w)) := by
  choose C hC using hb
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => ∑ k, |(h k).toFun x| * C k)
    (.of_forall fun s => (continuous_test h (hf s)).aestronglyMeasurable) ?_ ?_ ?_
  · filter_upwards [eventually_all.mpr hC] with s hs
    refine .of_forall fun x => (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hs k x) (abs_nonneg _)
  · exact integrable_finsetSum _ fun k _ =>
      (((h k).smooth.continuous.integrable_of_hasCompactSupport (h k).compact).abs.mul_const _)
  exact .of_forall fun x => tendsto_finsetSum _ fun k _ => (hl k x).const_mul _

theorem smooth_adjoint (hX : X ∈ smooth (time R) N) :
    X.adjoint ∈ smooth (time R) N :=
  star_mem hX

include hR hT hc hsym

theorem continuous_current (hz : z ∈ orbit (time R)) (hv : v ∈ orbit (time R))
    (hX : X ∈ smooth (time R) N) (k : Fin 3) : Continuous (current g z X v k) :=
  (continuous_boundary g hR hT hc hsym hz (smooth_orbit hX hv) k).sub
    (continuous_boundary g hR hT hc hsym (smooth_orbit (smooth_adjoint hX) hz) hv k)

theorem current_limit (hz : z ∈ orbit (time R)) (hv : v ∈ orbit (time R))
    (hX : X ∈ smooth (time R) N) (h : Fin 3 → Test) :
    Tendsto (fun s => test h (turn g z v (X.adjoint z) (X v) s)) (𝓝[>] 0)
      (𝓝 (test h (current g z X v))) := by
  have hv' := smooth_orbit hX hv
  have hz' := smooth_orbit (smooth_adjoint hX) hz
  refine test_limit h (turn_continuous g hR _ _ _ _) ?_ ?_
  · intro k x
    simp only [turn,point_matrix g hR]
    exact ((uniform g hR hT hc hsym hz hv' k).tendsto_at x).sub
      ((uniform g hR hT hc hsym hz' hv k).tendsto_at x)
  intro k
  obtain ⟨f,hf,_⟩ := limit g hR hT hc hsym hz hv' k
  obtain ⟨j,hj,_⟩ := limit g hR hT hc hsym hz' hv k
  refine ⟨‖f-j‖+1,?_⟩
  filter_upwards [(hf.sub hj).norm.eventually_le_const (lt_add_one _)] with s hs x
  simp only [turn,point_matrix g hR]
  exact ((row g hR z (X v) k s - row g hR (X.adjoint z) v k s).norm_coe_le_norm x).trans hs

theorem conserved (hd : g.Conserved hR hT) (hz : z ∈ orbit (time R)) (hv : v ∈ orbit (time R))
    (hX : X ∈ smooth (time R) N) (φ : Test) : test (gradient φ) (current g z X v) = 0 := by
  refine tendsto_nhds_unique (current_limit g hR hT hc hsym hz hv hX _) (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (turn_gradient g hR hT hd _ _ _ _ hs φ).symm

theorem tested (hz : z ∈ orbit (time R)) (hv : v ∈ orbit (time R))
    (hX : X ∈ smooth (time R) N) (h : Fin 3 → Test) :
    test h (current g z X v) = ⟪z,(Φ).field hc h ⟨X v,smooth_orbit hX hv⟩⟫_ℂ -
      ⟪X.adjoint z,(Φ).field hc h ⟨v,hv⟩⟫_ℂ := by
  have hl := ((tendsto_const_nhds (x := z)).inner (𝕜 := ℂ)
    ((Φ).field_tendsto hc h ⟨_,smooth_orbit hX hv⟩)).sub
    ((tendsto_const_nhds (x := X.adjoint z)).inner (𝕜 := ℂ)
      ((Φ).field_tendsto hc h ⟨v,hv⟩))
  refine tendsto_nhds_unique (current_limit g hR hT hc hsym hz hv hX h) (hl.congr fun s => ?_)
  exact (turn_smeared g hR hT z v (X.adjoint z) (X v) s h).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Trace
end
