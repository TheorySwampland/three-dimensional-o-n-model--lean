module

import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Fan.Window
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Magnetic.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Scaled.State
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Supply.Physical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The fixed large disk pays for the perturbation even when the
source reaches the time plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Scaled

open Critical Critical.Interaction Filter MeasureTheory NonGaussian
open Equator.Loop.Time
open Light.Plane (nested_le)
open QFTInfra.Foundation (Point)
open Planar.Recovery.Plane (Realization future)
open Planar.Recovery.Plane.Embedding (j j_vacuum)
open UniqueCFT.Modular.Inclusion (Kinematics)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter (ℕ × ℕ)}
    {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {Q : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {p : RealTest} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure Q π G (fun n => Planar.Recovery.Strong.Mesh.field S (probeUnit ν S p) (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S (probeUnit ν S p) (a n)) atTop (𝓝 Q))
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hu : (U : Filter ℕ) ≤ atTop) (hv : (V : Filter (ℕ × ℕ)) ≤ atTop.curry atTop)
    (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)

local notation "j₀" => j r hν hS ha hl hn hu (nested_le U hv) ht he
local notation "P₀" => Planar.Recovery.Plane.Physical.ground hν hS ha hl hn hu hv ht he

open Planar.Recovery.Plane.Cone.Physical (translation_vacuum)
open Planar.Recovery.Plane (space past halfSpace recordSpace)
open Rigid.Special.Axis
open UniqueCFT.Geometry.Pulse (plane)
open UniqueCFT.Modular.Table (translation)
open UniqueCFT.Entropy.Pulse (planeNet planeNet_open)
open Level.Even.Sign (shift shift_vacuum embedded image keeps)

local notation "T₀" => Planar.Recovery.Plane.Cone.Physical.translation hν hv (ht.mono_left hu)

open Shade (amount amount_pos limit limit_pos rest Bounds)
open Focus (source)
open Metric

theorem physical (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (K : Kinematics P₀)
    {c Δ A L δ e : ℝ} {z : Point 2} {F : Point 2 → ℝ} {X Y : Lp ℝ 2 Q.toMeasure}
    {hc : Stress.ConformalLaw Q Δ} {hd : Scales Q Δ}
    {hm : halfSpace Q future ⊓ halfSpace Q past = recordSpace Q}
    (hcov : Disk.Covers hd hc hm P₀ j₀)
    {hunit : Stress.UnitCovariance (Q.map fun w => c • w) Δ}
    (hΔ : Δ ∈ Set.Ioo (0:ℝ) 1) (hg : FirstZero.RegularLaw (Q.map fun w => c • w))
    (hL : 0 < L) (h : Upper (3-Δ) A F) (hA : 1 ≤ A)
    (a : Bounds Δ A L (limit L Δ A) δ e z) (h₀ : 0 < e)
    (hX : DensityReads hunit (future.indicator F) X)
    (hY : DensityReads hunit (future.indicator (rest F z δ)) Y)
    (he' : e ≤ 1/32) (he'' : Noise.cost (limit L Δ A)*e ≤ 1/2)
    (hx : MemLp (fun w => Real.exp (X w)) 2 Q.toMeasure)
    (hy : MemLp (fun w => Real.exp (Y w)) 2 Q.toMeasure) :
    Paid (planeNet (P₀).net (ball 0 L)) (P₀).vacuum
      (j₀ (fieldSource hx)) (j₀ (fieldSource hy)) e (fee L Δ A) := by
  obtain ⟨_,_,hm',-,-⟩ := Equator.Magnetic.reconstructs hν hS hp hQ
  have hj : j₀ (Planar.Recovery.Plane.vacuum Q) = (P₀).vacuum :=
    j_vacuum r hν hS ha hl hn hu (nested_le U hv) ht he
  have hact : Fan.Acts ((P₀).net.cut 0) j₀ hm'.1 c := by
    intro ψ Y hY hs
    exact RayReading.action r hν hS ha hl hn hu hv ht he hp hQ K hY hs
  have hA' := zero_lt_one.trans_le hA
  have hi := amount_pos hA' L Δ
  have hv' : 0 ≤ 3-Δ := by linarith only [hΔ.2]
  have k := Focus.upper hL hv' h hA'.le
  have k' : Upper (3-Δ) (amount L Δ A) (source L (3-Δ) (rest F z δ)) :=
    Focus.upper hL hv' (Cylinder.upper h z δ) hA'.le
  have hδ : Δ ∈ Set.Ioo (0:ℝ) (3/2) := ⟨hΔ.1,by linarith only [hΔ.2]⟩
  obtain ⟨U',hU⟩ := k.reads hunit hδ
  obtain ⟨V',hV⟩ := k'.reads hunit hδ
  have hu' := hU.exp_mem hΔ hg k hi
  have hw' := hV.exp_mem hΔ hg k' hi
  obtain ⟨hb,hp'⟩ := state hν hS hp hQ hn hd hc hm hΔ hg hj
    (angleReach r hν hS ha hl hn hu hv ht he hp hQ) hact hL h hA a h₀ hU hV he' he'' hu' hw'
  obtain ⟨u,hΩ,hM,hj'⟩ := hcov.inverse hL
  have hx' : u (j₀ (fieldSource hx)) = j₀ (fieldSource hu') := by
    rw [hj']
    exact congrArg j₀ (Inversion.source hd hc hm _ (Disk.circle_pos hL) hΔ h hA'.le hX hU hx hu')
  have hy' : u (j₀ (fieldSource hy)) = j₀ (fieldSource hw') := by
    rw [hj']
    exact congrArg j₀ (Inversion.source hd hc hm _ (Disk.circle_pos hL) hΔ
      (Cylinder.upper h z δ) hA'.le hY hV hy hw')
  refine ⟨?_,hp'.transport u hΩ hM ?_⟩
  · rw [← u.norm_map,map_sub,hx',hy']
    exact hb
  rw [map_smul,map_sub,hx',hy']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Scaled
