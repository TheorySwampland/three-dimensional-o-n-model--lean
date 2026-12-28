module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Limit.Pairing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Root.Condition

/-! Continuity of the exact uncut triangle response, with moving
center and phase. This is the continuous analogue of the coefficient
measurability used in the lattice conditioning argument. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net

open Critical NonGaussian QFTInfra.Foundation MeasureTheory Filter
open Critical.Interaction hiding radius
open scoped Topology RealInnerProductSpace

namespace Full

open Scaling Fixed Fixed.Construction Fixed.Construction.Mesh
open QFTInfra.WightmanAxiom (JointDistribution)
open Response (mesh velocity)
open Response.Root (Weight)
open Response.Flux
open Law.Limit (spacing window)
open Law.Sensor (table intensity measurement)

open Response
open Matrix
open scoped ContDiff

variable {Ω : Type} [TopologicalSpace Ω] {x y z : Ω → Point 2}

private theorem continuous_cross (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun a' => x a' ⨯₃ y a') := by
  apply continuous_pi
  intro i
  rw [show (fun a' => (x a' ⨯₃ y a') i) =
    (fun a' => ![x a' 1 * y a' 2 - x a' 2 * y a' 1,
      x a' 2 * y a' 0 - x a' 0 * y a' 2, x a' 0 * y a' 1 - x a' 1 * y a' 0] i) from rfl]
  fin_cases i <;> dsimp <;> fun_prop

private theorem continuous_dot (hx : Continuous x) (hy : Continuous y) :
    Continuous (fun a' => x a' ⬝ᵥ y a') := by
  unfold dotProduct
  fun_prop

attribute [local fun_prop] continuous_cross continuous_dot

private theorem continuous_interval {f : Ω → ℝ → ℝ} (hf : Continuous f.uncurry) :
    Continuous (fun p => ∫ t in (0:ℝ)..1, f p t) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf _ _

theorem continuous_triangle {v : Point 2 → Point 2} (hv : Continuous v)
    (hx : Continuous x) (hy : Continuous y) (hz : Continuous z) :
    Continuous (fun p => Flux.triangle v (x p) (y p) (z p)) := by
  unfold Flux.triangle
  apply continuous_interval
  unfold Function.uncurry
  apply continuous_interval
  unfold Function.uncurry Flux.point Flux.ray
  fun_prop

theorem continuous_rigid {v : Point 2 → Point 2} (hv : ContDiff ℝ ∞ v) :
    Continuous (Flux.rigid v) := by
  have ha : Continuous (fun p => Flux.angular (fderiv ℝ v p)) := by
    have hd := hv.continuous_fderiv (by simp)
    apply continuous_pi
    intro i
    fin_cases i <;> dsimp [Flux.angular] <;> fun_prop
  exact (hv.continuous.sub (continuous_cross continuous_id ha)).prodMk
    ha

private theorem continuous_arm {p : Ω → Chain.Probe} (hx : Continuous x) (hp : Continuous p) :
    Continuous (fun a' => Chain.arm (x a') (p a')) := by
  unfold Chain.arm
  fun_prop

private theorem continuous_global (hx : Continuous x) (b : Chain.Label) :
    Continuous (fun a' => Chain.globalProbe (x a') b) := by
  unfold Chain.globalProbe Chain.moment
  fun_prop

private theorem continuous_velocity {p : Ω → Chain.Motion}
    (hp : Continuous p) (hx : Continuous x) :
    Continuous (fun a' => Chain.velocity (p a') (x a')) := by
  unfold Chain.velocity
  fun_prop

attribute [local fun_prop] continuous_arm continuous_global continuous_velocity

variable {p q r : Ω → Chain.Probe} {F : Ω → Chain.Motion}

private theorem continuous_first (hx : Continuous x) (hF : Continuous F)
    (hp : Continuous p) (hq : Continuous q) :
    Continuous (fun a' => Chain.first (x a') (F a') (p a') (q a')) := by
  unfold Chain.first
  fun_prop

private theorem continuous_polar (hx : Continuous x) (hy : Continuous y) (hz : Continuous z) :
    Continuous (fun a' => Chain.polar (x a') (y a') (z a')) := by
  unfold Chain.polar
  fun_prop

private theorem continuous_triVolume (hp : Continuous p) (hq : Continuous q)
    (hr : Continuous r) :
    Continuous (fun a' => Chain.triVolume (p a') (q a') (r a')) := by
  unfold Chain.triVolume
  fun_prop

attribute [local fun_prop] continuous_first continuous_polar continuous_triVolume

private theorem continuous_second (hx : Continuous x) (hy : Continuous y)
    (hF : Continuous F) (hp : Continuous p) (hq : Continuous q) (hr : Continuous r) :
    Continuous (fun a' => Chain.second (x a') (y a') (F a') (p a') (q a') (r a')) := by
  dsimp only [Chain.second, Chain.angular, Chain.axial, Chain.vertex, Chain.center]
  fun_prop

attribute [local fun_prop] continuous_second

private theorem continuous_rigidFlux (hx : Continuous x) (hy : Continuous y)
    (hz : Continuous z) (hF : Continuous F) :
    Continuous (fun a' => Chain.rigidFlux (F a') (x a') (y a') (z a')) := by
  unfold Chain.rigidFlux Chain.centroid
  fun_prop

attribute [local fun_prop] continuous_rigidFlux

theorem continuous_coefficient {J : Point 2 → Chain.Motion}
    {H : Point 2 → Point 2 → Point 2 → ℝ} (hJ : Continuous J)
    (hH : ∀ x y z : Ω → Point 2, Continuous x → Continuous y → Continuous z →
      Continuous (fun a' => H (x a') (y a') (z a'))) {n : ℕ}
    {X : Ω → Fin n → Point 2} (hX : Continuous X) (b : Fin n → Posterior.Axis) :
    Continuous fun a' => Chain.coefficient J H n (X a') b := by
  by_cases h₂ : n = 2
  · subst n
    simp only [Chain.coefficient, Chain.two]
    fun_prop
  by_cases h₃ : n = 3
  · subst n
    have ht := hH (fun a' => X a' 0) (fun a' => X a' 1) (fun a' => X a' 2)
      (by fun_prop) (by fun_prop) (by fun_prop)
    simp only [Chain.coefficient, Chain.three, Chain.delta, Chain.centroidMotion]
    refine Continuous.add ?_ (Continuous.mul (Continuous.sub ?_ ht) ?_) <;> fun_prop
  simp only [Chain.coefficient_zero h₂ h₃]
  exact continuous_const

def smoothWeight {I : Type} (ψ : RealTest) (T : Grid.Table I)
    (h : ℝ) (o e : Point 2) : Weight I :=
  Response.Root.correction (Flux.field (velocity ψ)) T h o e

theorem continuous_weight {I : Type} (ψ : RealTest) (T : Grid.Table I)
    (h : ℝ) (n : ℕ) (i : Fin n → I) (b : Fin n → Posterior.Axis) :
    Continuous (fun o => smoothWeight ψ T h o 0 n i b) := by
  have hs := Flux.field_smooth (velocity ψ)
  have hp : Continuous (fun o => Response.Root.points T h o 0 n i) := by
    unfold Response.Root.points
    fun_prop
  exact continuous_const.mul (continuous_coefficient (continuous_rigid hs)
    (fun _ _ _ => continuous_triangle hs.continuous) hp b)

theorem weight_eq {I : Type} {T : Grid.Table I}
    (ψ : RealTest) {h M : ℝ} (ht : T.pos T.root = 0) (hh : 0 < h)
    (hM : 1 ≤ M) {o e : Point 2} (he : ‖e‖ ≤ h) (hs : 2 * (h*M) ≤ 1/4)
    {n : ℕ} {i : Fin n → I} (hi : Grid.Included T M n i) (b : Fin n → Posterior.Axis) :
    smoothWeight ψ T h o e n i b = Response.Root.exactWeight ψ T h o e n i b := by
  rw [Response.Root.exactWeight, Flux.coefficient_near ψ
    (Flux.close hs (Response.Root.points_bound ht hh hM he o hi))]
  rfl

theorem weight_split {I : Type} {T : Grid.Table I}
    (ψ : RealTest) {h M : ℝ} (ht : T.pos T.root = 0) (hh : 0 < h)
    (hM : 1 ≤ M) {o e : Point 2} (he : ‖e‖ ≤ h) (hs : 2 * (h*M) ≤ 1/4)
    {n : ℕ} {i : Fin n → I} (hi : Grid.Included T M n i) (b : Fin n → Posterior.Axis) :
    smoothWeight ψ T h o e n i b =
      Response.Root.affine (strain (velocity ψ) o) T n i b +
      Response.Root.correction (Flux.quadratic (Flux.field (velocity ψ)) o) T h o e n i b +
      Response.Root.correction (Flux.remainder (Flux.field (velocity ψ)) o) T h o e n i b :=
  (weight_eq ψ ht hh hM he hs hi b).trans (Response.Root.split ψ ht hh hM he hs _ hi _)

end Full

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net
end
