module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Near.Collar.Setup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! On the reflected side the localized perturbation suffices for
the first variation. For the symmetric increment it is essential
to interpolate before multiplying by the unsmoothed face. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Collar

open Critical Critical.Interaction Real Set MeasureTheory NonGaussian
open Collision (State)
open Selection.Letter.Packet.Field.Plane (zeroMirror)
open QFTInfra.Foundation (Point)
open Near.Rim (odd even)
open Mean (profile sample)
open Ward (atField)
open scoped ContDiff

variable {Q : FieldLaw 2} {a Δ κ c l T m s ε C r L : ℝ} {x : Point 2}
    {hu : Stress.UnitCovariance (Q.map fun w => a • w) Δ}

def singleLoss (hu : Stress.UnitCovariance (Q.map fun w => a • w) Δ) (κ T s ε C : ℝ) :=
  leak hu κ T ε C + odd Δ T (2*s) / T * Band.pressure hu (2*T)

def pairLoss (hu : Stress.UnitCovariance (Q.map fun w => a • w) Δ) (κ T s ε C r L : ℝ) :=
  2*leak hu κ T ε C + Local.loss hu T ε (odd Δ T (2*s)) (even Δ T (2*s)) r L

structure Control (s E E₁ E₂ : ℝ) (p q u : Point 2 → ℝ) : Prop where
  far : ∀ x, radius x ≤ 2 → 3*s ≤ axis x → |p x-u x| ≤ E ∧ |q x-u x| ≤ E
  near : ∀ x, radius x ≤ 2 → axis x ≤ 3*s →
    |p x-u x| ≤ E₁ ∧ |q x-u x| ≤ E₁ ∧ |p x+q x-2*u x| ≤ E₂

theorem reference {B : ℝ} (hz : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure)
    (hΔ : Δ ∈ Ioo (0:ℝ) (3/2)) (hT : 0 ≤ T) (hε : 0 < ε)
    (w : Split.Reading hu B T (cap (3-Δ) 0)) (x : Point 2) :
    profile w.φ ε x = atField (T • Local.uniform hu hz) (reading hu (sample hε x)) := by
  have ht := w.bulk
  have he : radial (3-Δ) T (cap (3-Δ) 0) = fun y => T*Sphere.weight (3-Δ) y := by
    funext y
    simp [radial,source,cap]
  have hb := (congrArg (fun F => Density.Bulk hu F w.X) he).mp ht
  obtain ⟨B',f,hf,hl⟩ := Local.uniform_bulk hu hz hΔ hT
  have h₁ := tendsto_nhds_unique (hb.limit hΔ hf) hl
  rw [Mean.profile_read w.law hε,h₁]

variable {ν : State} {S : LatticeFamily} {p : RealTest}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hd : Scales Q Δ)
    (hc : Stress.ConformalLaw (Rigid.normalizedLaw Q) Δ)
    (hz : MeasurePreserving zeroMirror Q.toMeasure Q.toMeasure)

local notation "u₀" => And.left (And.right (Sphere.calibrate hν hS hp hQ hd))
local notation "d" => (3-Δ)
local notation "A" => upper d κ T
local notation "U₀" => (T • Local.uniform u₀ hz : Lp ℝ 2 Q.toMeasure)
local notation "V" => Split.Reading u₀ A T

include hc hz in
theorem profiles (h : Setup u₀ κ l T m s ε C r L) (hcos : |c| ≤ κ)
    (v : V (shape d c s)) (v' : V (shape d (-c) s)) (w : V (cap d 0)) :
    Control s (leak u₀ κ T ε C) (singleLoss u₀ κ T s ε C) (pairLoss u₀ κ T s ε C r L)
      (profile v.φ ε) (profile v'.φ ε) (profile w.φ ε) := by
  have hr := (Sphere.calibrate hν hS hp hQ hd).2.2
  have hcos' : |-c| ≤ κ := (abs_neg _).trans_le hcos
  constructor
  · intro x hx hx'
    rw [reference hz h.dim h.source.le h.probe w x]
    exact ⟨far hc hr h hz hcos hx hx' v,far hc hr h hz hcos' hx hx' v'⟩
  intro x hx hx'
  have ha : |axis x| ≤ 3*s := (abs_of_nonneg (axis_nonneg hx)).trans_le hx'
  let Z := reading u₀ (sample h.probe x)
  let f := change Δ T (hcos.trans_lt h.angle) h.width x
  let g := change Δ T (hcos'.trans_lt h.angle) h.width x
  let M := fun b => atField (U₀ + reading u₀ b) Z
  have hv : |profile v.φ ε x-M f| ≤ leak u₀ κ T ε C := localize hc hr h hz hcos hx ha v
  have hv' : |profile v'.φ ε x-M g| ≤ leak u₀ κ T ε C := localize hc hr h hz hcos' hx ha v'
  have hf := change_small h.degree h.source (hcos.trans_lt h.angle) h.width h.thin ha
  have hg := change_small h.degree h.source (hcos'.trans_lt h.angle) h.width h.thin ha
  have he := pair_small h.degree h.source (hcos.trans_lt h.angle) (hcos'.trans_lt h.angle)
    h.width h.thin ha
  have hi {b : RealTest} (hb : Local.Small Δ x (2*gap s) (odd Δ T (2*s)) b) :
      |M b-atField U₀ Z| ≤ odd Δ T (2*s)/T * Band.pressure u₀ (2*T) := by
    simpa only [one_mul,one_smul] using Local.single hν hS hp hQ hd hc hz h.source h.probe
      h.first.nonneg hb zero_le_one ((one_mul _).trans_le h.fit_odd)
  rw [reference hz h.dim h.source.le h.probe w x]
  refine ⟨(abs_sub_le _ _ _).trans (add_le_add hv (hi hf)),
    (abs_sub_le _ _ _).trans (add_le_add hv' (hi hg)),?_⟩
  have hpair : |M f+M g-2*atField U₀ Z| ≤
      Local.loss u₀ T ε (odd Δ T (2*s)) (even Δ T (2*s)) r L :=
    Local.pair hν hS hp hQ hd hc hz h.source (mul_pos two_pos (gap_pos h.width)) h.probe
      h.step h.reach h.first h.second hf hg he
  have hadd := (abs_add_le _ _).trans (add_le_add hv hv')
  rw [← two_mul] at hadd
  refine le_trans (le_of_eq (congrArg abs ?_)) ((abs_add_le _ _).trans (add_le_add hadd hpair))
  unfold Z
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Near.Collar
end
