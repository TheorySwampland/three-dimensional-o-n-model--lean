module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Flux.Pole.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Flux.Pole.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Flux.Pole.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Ward.Single.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Radial.Vertical.Interval
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The near box can shrink at the same rate as the shell while
the remote one stays fixed. Only the outer charge must be held
constant when a different representative is chosen. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Flux.Pole

open QFTInfra.Foundation Critical NonGaussian Filter MeasureTheory
open Stress.Fixed (Observable IsScalarProbe)
open Axis.Purity.Insert (Grid Column)
open Selection.Network.Mobius (Table)
open Selection.Network.Eliminate.Origin.Cap.Traction
open Selection.Network.Eliminate.Origin.Cap.Traction.Remote (Box Samples)
open Selection.Network.Eliminate.Origin.Cap.Traction.Flux (charge enlarge)
open Stress.WardFlux (specialField special_smooth)
open Stress.WardFlux.Single (Killing)
open Radial.Vertical (tensor)
open Thermal.Exclusion.Detection.Mixing (Priced)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {hν : IsFreeBoundaryState betaChi ν}
    {u : Ultrafilter ℕ} {t : ℕ → ℝ} {g : Grid hν u t} (K : Column g)
    {d D v A B : ℝ} {X Y : Box u g.a} {Λ : Table →ₗ[ℝ] ℝ}

structure Wall (K : Column g) (Y : Box u g.a) (A D a : ℝ) (k : Fin 3) (d : ℝ)
    (X : Box u g.a) (Λ : Table →ₗ[ℝ] ℝ) : Prop where
  center : X.point = 0
  size : X.size = d/64
  price : X.bound = A/(d/64)^3
  scalar : ∀ᶠ i in u, WallFilter.Scalar (X.placed i)
  read : ∃ B : ℝ, ∃ hB : 0 ≤ B,
    Samples hν (g.mesh g.follows_cell hB) (X.placed * Y.placed) u Λ
  view : Dual.View hν g.F g.p K.system K.tensor K.table K.step K.M K.δ
    (2*X.size) Y.size Y.point Λ
  value : a = charge (Radial.Vertical.tensor K Λ) (fun y => specialField y k) (enlarge D)

variable {K} {a : ℝ} {k : Fin 3} (w : Wall K Y A D a k d X Λ)

include w in
theorem Wall.free (hd : 0 < d) (hY : 10*Y.size + 2*D < ‖Y.point‖)
    (x : Point 2) (hx : x ∈ region d D) : Dual.Free (2*X.size) Y.size Y.point x := by
  constructor
  · rw [w.size]
    linarith [hx.1]
  have he := dist_triangle 0 x Y.point
  rw [dist_zero_left,dist_zero_left] at he
  linarith [hx.2]

include w in
theorem Wall.flat (hd : 0 < d) (hY : 10*Y.size + 2*D < ‖Y.point‖) :
    Radial.Cylinder.Flat (Radial.Vertical.tensor K Λ) (fun y => specialField y k) (region d D) :=
  ⟨fun x hx => w.view.tensor_continuousAt (w.free hd hY x hx),
    fun hψ hc hf => w.view.charge_zero (special_smooth k) (Killing.special k)
      hψ hc fun x hx => w.free hd hY x (hf x hx)⟩

include w in
theorem Wall.entries (hd : 0 < d) (hD : d ≤ D) (hY : 10*Y.size + 2*D < ‖Y.point‖)
    (x : Point 2) (hx : x ∈ region 1 1) : Entries K X Y (Radial.Vertical.tensor K Λ) (d • x) := by
  obtain ⟨B,hB,hs⟩ := w.read
  have hsep : 10*(2*X.size+Y.size) < ‖Y.point‖ := by rw [w.size]; linarith
  intro ρ i j
  refine entry K (ρ := ρ) w.center hsep (w.free hd hY _ ?_) hs w.view
    (by rw [w.size]; positivity) i j
  rw [region,Set.mem_ofPred_eq,frame_norm,norm_smul,Real.norm_of_nonneg hd.le]
  exact ⟨le_mul_of_one_le_right hd.le hx.1,(mul_le_mul_of_nonneg_left hx.2 hd.le).trans
    (by linarith)⟩

theorem wall_zero (hP : g.Q ∈ primaryLaws ν g.F g.p) (hA : 0 < A) (hD : 0 < D)
    (hY : 10*Y.size + 2*D < ‖Y.point‖) (hy : ∀ᶠ i in u, IsScalarProbe (Y.placed i))
    (hwall : ∀ᶠ d : ℝ in 𝓝[>] 0, ∃ X Λ, Wall K Y A D a k d X Λ) : a = 0 := by
  obtain ⟨C,hC,hc⟩ := Stress.Fixed.Construction.WallGate.cost_inner Current.bounded_twist
  obtain ⟨L,_,hw⟩ := weight_bound
  obtain ⟨B,_,η,hη,hg⟩ := guard g K hP Y hy (by positivity : 0 < D/8) (by linarith)
  apply vanish (C := B) (M := basis K C A L) (k := k) (D := D) hη
  filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < D/64),hwall] with d hd he
  obtain ⟨X,Λ,w⟩ := he
  have ht : d ≤ D := by linarith [hd.2]
  exact ⟨Radial.Vertical.tensor K Λ,ht,w.flat hd.1 hY,w.value,fun x hx =>
    estimate K hc hC hd.1 hA X Y w.center w.size w.price hx (hw x hx)
      w.scalar hg (by linarith [hd.2]) _ (w.entries hd.1 ht hY x hx) k⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Flux.Pole
end
