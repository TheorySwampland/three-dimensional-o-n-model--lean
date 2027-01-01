module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cube.Gibbs
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Cube.Single
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Surface
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Single.Fit

/-! A two-center shift admits both the exact resampling identity and the single-wall second moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Magnet

open Critical MeasureTheory NonGaussian
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.WallGate.Door (predict predict_depends predict_continuous)
open Equator.Window.Ramp.Budget.Plan.Scale (State leg leg_pos Growth)
open Selection.Observation.Estimate
open Magnetic.Word.Cube (Good)
open scoped Classical Topology
variable {ν : State} {M C B α b K U : ℝ} {r N s l d k : ℕ} {X Y : Observable}

open Survey (axis)
open StatisticalMechanics (shift)
open Real
open Meet.Marker (Second word)
open Meet.Calibration (Ratio)
variable {x : Site} {D : ℕ} {η u : ℝ} {F G : Observable}

def pair (ν : State) (X Y : Observable) (D : ℕ) :=
  ∫ σ, X σ * Y (StatisticalMechanics.shift (axis D) σ) ∂ν.toMeasure

theorem norm_axis (D : ℕ) : ‖axis D‖ = (D:ℝ) := by
  simp [axis,Pi.norm_single]

theorem clear (hn : 1 ≤ N) (hd : 16*N ≤ D) :
    Cube.Clear (fun _ : Fin 2 => N) ![0,axis D] := by
  have h₀ : 8*((N:ℝ)+N) ≤ D := by exact_mod_cast (by omega : 8*(N+N) ≤ D)
  refine ⟨fun _ => hn,?_⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [norm_axis]

theorem unchanged (hν : IsFreeBoundaryState betaChi ν)
    (hn : 1 ≤ N) (hd : 16*N ≤ D) (hx : Continuous X)
    (hs : DependsOn X (box N : Set Site)) (hy : Continuous Y)
    (ht : DependsOn Y (box N : Set Site)) :
    pair ν (predict N X) (predict N Y) D = pair ν X Y D := by
  have hf : Cube.Supported (fun _ : Fin 2 => N) ![X,Y] := by
    intro i
    fin_cases i
    · exact ⟨hx,hs⟩
    exact ⟨hy,ht⟩
  have he := (clear hn hd).gibbs hf hν Finset.univ
  have h₀ (σ : SpinConfiguration 2) : StatisticalMechanics.shift 0 σ = σ := by
    funext i
    simp [StatisticalMechanics.shift]
  simpa only [pair,Meet.Marker.word,Fin.prod_univ_two,Cube.shifted,Cube.wall,Matrix.cons_val_zero,
    Matrix.cons_val_one,h₀] using he

theorem second (hc : Cube.Cost ν C) (hn : 1 ≤ N)
    (hx : Good N X B) (x : Site) :
    Second ν.toMeasure (fun σ => X (StatisticalMechanics.shift x σ)) (C*B) := by
  have h : Cube.Clear (fun _ : Unit => N) (fun _ => x) :=
    ⟨fun _ => hn,fun _ _ e => (e (Subsingleton.elim ..)).elim⟩
  exact hc.single (F := fun _ => X) (MeasurePreserving.id _) h () hx

theorem initial (hc : Cube.Cost ν C) (hn : 1 ≤ N)
    (hx : Good N X B) : Second ν.toMeasure X (C*B) := by
  have he (σ : SpinConfiguration 2) : StatisticalMechanics.shift 0 σ = σ := by
    funext i
    simp [StatisticalMechanics.shift]
  simpa only [he] using second hc hn hx 0

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Magnet
end
