module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Torque.Displace
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Torque.Walk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A fixed price wall for the remainder gives a uniform quadratic
bound for every stress entry on the annulus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Torque

open QFTInfra.Foundation Filter MeasureTheory Critical NonGaussian
open Stress.Fixed
open Stress (Tensor)
open Axis.Purity.Insert (Grid Column)
open Selection.Network.Mobius (Table)
open Selection.Network.Mobius.Table (place)
open Selection.Network.Eliminate.Origin.Cap.Traction
open Selection.Network.Eliminate.Origin.Cap.Traction.Remote (Box)
open Source.Flux.Pole (region value)
open Radial.Vertical (tensor)
open QFTInfra.LatticeMaximalCorrelation (shift)
open scoped Topology ContDiff

variable {u : Ultrafilter ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {hν : IsFreeBoundaryState betaChi ν} {t : ℕ → ℝ} {g : Grid hν u t}
    {D : ℝ} {X Y Z : ℕ → Observable} {W : Box u g.a}
    {Λ : Selection.Network.Mobius.Table →ₗ[ℝ] ℝ} {K : Column g} {T U S : Point 2 → Tensor}

open Gap.Compact (ProductControl)

private theorem estimate (K : Column g) {C : ℝ}
    (hc : ProductControl ν C) (hC : 0 < C) (A W : Box u g.a)
    (hd : 0 < D) (ha : A.point = 0) (hb : A.size = D/64) (hf : Far D W)
    {x : Point 2} (hx : x ∈ Source.Flux.Pole.region D D) (j k : Fin 3) :
    ∀ᶠ p in (𝓝[>] (0:ℝ)).curry (u : Filter ℕ), |read K A.placed W.placed g.cell x j k p| ≤
      C^3 * (A.bound * W.bound * (2 * (K.M/(D/64)^3))) := by
  refine eventually_curry_iff.mpr ?_
  filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < D/128)] with e he
  have he' : 2*e < D/64 := by linarith only [he.2]
  have hr : 0 < D/64 := by positivity
  have hM := K.templates.size.2.2.1
  have hε : 0 < K.M/(D/64)^(3:ℝ) := by positivity
  have hz := scaled_ball K.templates j k he.1 he'
  have hp := K.templates.price j k e he.1 _ he'
  let m := g.mesh g.follows_cell hr.le
  let B := Box.probe hν m g.large x hr hz hp hε
  have hw : B.placed = g.read g.cell (place x (Selection.Network.Eliminate.Origin.Cap.Traction.scaled K.Δ e (K.table j k))) :=
    Box.probe_placed hν m g.large x hr hz hp hε
  have hv : B.bound = 2 * (K.M/(D/64)^3) := by
    change K.M/(D/64)^(3:ℝ) + K.M/(D/64)^(3:ℝ) = _
    rw [two_mul,← Real.rpow_natCast _ 3]
    norm_num
  have h₁ : 10*(A.size+W.size) < dist A.point W.point := by
    rw [ha,dist_zero_left]
    unfold Far at hf
    linarith only [hd,hf,hb]
  have h₂ : 10*(A.size+B.size) < dist A.point B.point := by
    change 10*(A.size+D/64) < dist A.point x
    rw [ha,dist_zero_left]
    linarith only [hd,hb,hx.1]
  have h₃ : 10*(W.size+B.size) < dist W.point B.point := by
    change 10*(W.size+D/64) < dist W.point x
    rw [dist_eq_norm]
    unfold Far at hf
    linarith only [hd,hf,hx.2,norm_le_norm_sub_add W.point x]
  have ht := Box.triple A W B hc hC h₁ h₂ h₃
  rw [hv] at ht
  filter_upwards [ht] with n hn
  have ht' : read K A.placed W.placed g.cell x j k (e,n) =
      ∫ σ, A.placed n σ * W.placed n σ * B.placed n σ ∂ν.toMeasure := by
    rw [hw]
    exact integral_congr_ae (.of_forall fun _ => mul_comm _ _)
  rwa [ht']

theorem residual {C H h : ℝ} (hc : ProductControl ν C) (hC : 0 < C)
    (ht : Tracks K X W.placed T D) {d : ℕ → Site} {a : Point 2}
    (hd : Tendsto (fun n => Stress.position (g.a n) (d n)) atTop (𝓝 a))
    (ha : ‖a‖ < D/4)
    (hu : Tracks K X (slide W (hd.mono_left g.large)).placed U D)
    (hs : Tracks K Z (slide W (hd.mono_left g.large)).placed S D)
    (hf : Far D (slide W (hd.mono_left g.large)))
    (A : Box u g.a) (ho : A.point = 0) (hb : A.size = D/64) (hp : A.bound = H*h^2)
    (he : ∀ n, A.placed n = shift (d n) (X n) - X n - h • Z n)
    (x : Point 2) (hx : x ∈ Source.Flux.Pole.region D D) (j k : Fin 3) :
    |T (x-a) j k - U x j k - h*S x j k| ≤
      (C^3 * (H * W.bound * (2*(K.M/(D/64)^3)))) * h^2 := by
  let W' := slide W (hd.mono_left g.large)
  have hD : 0 < D := by linarith only [ha,norm_nonneg a]
  have hh := within_band hD hx
  have ht' := ht.displace hd (shift_band ha hx) j k
  have hl := ((ht'.sub (hu.reads x hh g.follows_cell j k)).sub
    ((hs.reads x hh g.follows_cell j k).const_mul h)).abs
  have : ((𝓝[>] (0:ℝ)).curry (u : Filter ℕ)).NeBot := by
    constructor
    intro hc'
    have hu' : ∀ᶠ _ in (𝓝[>] (0:ℝ)).curry (u : Filter ℕ), False := by simp [hc']
    exact (eventually_curry_iff.mp hu').exists.choose_spec.exists.choose_spec
  refine le_of_tendsto hl (eventually_curry_iff.mpr ?_)
  filter_upwards [eventually_curry_iff.mp (estimate K hc hC A W' hD ho hb hf hx j k)]
    with e he'
  filter_upwards [he',ht.bounded,hs.bounded,W'.bounded] with n hn hX hZ hW
  have hEq : A.placed = fun n => shift (d n) (X n) - X n - h • Z n := funext he
  rw [hEq,read_sub K (X := fun n => shift (d n) (X n)) (Y := X) (Z := Z) (W := W')
    (hX.translate _) hX hZ hW,hp] at hn
  exact hn.trans_eq (by change C^3 * (H*h^2 * W.bound * _) = _; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Torque
end
