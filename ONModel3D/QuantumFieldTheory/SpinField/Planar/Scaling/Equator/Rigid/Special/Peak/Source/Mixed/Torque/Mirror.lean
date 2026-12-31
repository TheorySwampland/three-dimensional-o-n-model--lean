module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Flux.Pole.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Angular.Secant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A transverse shift commutes with reflection. Translate the
center of the box, keeping the same prediction radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Torque

open QFTInfra.Foundation Filter MeasureTheory Critical
open QFTInfra.Lattice.MaximalCorrelation (axisReflection signedPermutation)
open QFTInfra.LatticeMaximalCorrelation (shift shift_shift)
open Stress.Fixed Stress.Fixed.Construction
open Selection.Network.Eliminate.Origin.Cap.Traction.Remote (Box)
open Selection.Threshold (Fiber)
open Equator.Peak.Wall.Width (Reading)
open Thermal.Exclusion.Delete.Exterior (time_order radius_limit)
open Thermal.Exclusion.Detection.Mixing (Priced)
open Source.Flux.Pole (reflect reflect_placed)
open Radial.Forecast (Experiment)
open scoped Topology

variable {u : Ultrafilter ℕ} {a : ℕ → Spacing} {d : ℕ → Site} {v : Point 2}

def slide (Y : Box u a)
    (hd : Tendsto (fun n => Stress.position (a n) (d n)) u (𝓝 v)) : Box u a :=
  { Y with
    point := v + Y.point
    center := fun n => d n + Y.center n
    tracks := (hd.add Y.tracks).congr fun n => by
      funext j
      simp only [Stress.position,Pi.add_apply,Int.cast_add,mul_add] }

theorem slide_placed (Y : Box u a)
    (hd : Tendsto (fun n => Stress.position (a n) (d n)) u (𝓝 v)) (n : ℕ) :
    (slide Y hd).placed n = shift (d n) (Y.placed n) := by
  change shift (d n + Y.center n) (Y.read n) = shift (d n) (shift (Y.center n) (Y.read n))
  rw [shift_shift]

theorem commute {w : Site} (hw : w 2 = 0) (r : ℕ) (X : Observable)
    (σ : SpinConfiguration 2) :
    shift w (fun τ => X (τ ∘ axisReflection 2 (2*(r:ℤ)))) σ =
      shift w X (σ ∘ axisReflection 2 (2*(r:ℤ))) := by
  refine congrArg X (funext fun p => congrArg σ (funext fun j => ?_))
  by_cases hj : j = 2
  · subst j
    simp [axisReflection,hw]
  simp [axisReflection,hj]

variable {P : Fiber} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (E : Radial.Forecast.Experiment u P H) {p : ℕ → ℕ} {R b B : ℝ} {Y : ℕ → Observable} {y : H}

def Tested (R : ℝ) (W : Box u E.mesh.spacing) (y : H) : Prop :=
  ∃ Y, Reading E.C E.N E.j Y R y ∧ ∀ᶠ n in u,
    IsBoundedObservable (Y n) ∧ DependsOn (Y n) (box (E.cut R n) : Set Site) ∧
      ∀ σ, W.placed n σ = Y n (σ ∘ axisReflection 2 (2*(E.cut R n:ℤ)))

theorem slide_test (hR : 0 < R) (hb : 0 < b)
    (hp : Tendsto (fun n => (p n:ℝ)/E.N n) u (𝓝 b)) (hY : Priced ↑u p Y B)
    (hsmall : 32*b ≤ R) (hd : Tendsto (fun n => Stress.position (E.mesh.spacing n) (d n)) u (𝓝 v))
    (hzero : ∀ n, d n 2 = 0) (hbox : ∀ᶠ n in u, d n ∈ box ⌊R/4 * E.N n⌋₊)
    (hy : Reading E.C E.N E.j (fun n => shift (d n) (Y n)) R y) :
    Tested E R (slide (reflect E hR hb hp hY) hd) y := by
  have ht := E.planes.top
  have hq := radius_limit ht (by positivity : 0 < R/4)
  have h₂ : Tendsto (fun n => ((⌊R/4 * E.N n⌋₊ + ⌊R/4 * E.N n⌋₊:ℕ):ℝ)/E.N n) u
      (𝓝 (R/4+R/4)) := by
    simpa only [Nat.cast_add,add_div] using hq.add hq
  refine ⟨_,hy,?_⟩
  filter_upwards [hY,hbox,(time_order ht hp hq (by linarith)).1,
    (time_order ht h₂ (E.cut_ratio hR) (by linarith)).1] with n h h₁ h₃ h₄
  refine ⟨h.1.translate _,dependsOn_box_mono h₄.le
    (Angular.shifted_support (dependsOn_box_mono h₃.le h.2.1) h₁),fun σ => ?_⟩
  rw [slide_placed,← commute (hzero n)]
  exact congrArg (fun X : Observable => shift (d n) X σ)
    (funext (reflect_placed E hR hb hp hY n))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Torque
end
