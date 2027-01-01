module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Arc.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Survey.Continue
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Collar.Actual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! One embedded disk family suffices for all the estimates along a compact magnetic path. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Arc


open Critical Critical.Interaction Filter MeasureTheory Set Real
open NonGaussian (betaChi)
open QFTInfra.Foundation (Point)
open Planar.Recovery.Plane (space future)
open Planar.Recovery.Plane.Footprint (planeLift)
open UniqueCFT.Modular
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open Scalar (Test Placement)
open scoped Topology InnerProductSpace Matrix

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Q : FieldLaw 2} {j : space Q →ₗᵢ[ℂ] H}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {m : MomentFamily 2} {hm : RepresentsMoments Q m} {c Δ A s R θ : ℝ}
    {G : Ground H} {U : Motion H} {k : Keeps Q Level.Even.Sign.antipode}
    {d : Scalar.Law Q c Δ} {b : Test Q c} {w : ℂ}

open Metric
open Fast (vector)

structure Supply (G : Ground H) (j : space Q →ₗᵢ[ℂ] H) (d : Scalar.Law Q c Δ) : Prop where
  action : ∃ (m : MomentFamily 2) (hm : RepresentsMoments Q m), Fan.Acts (G.net.cut 0) j hm c
  available : ∀ A : ℝ, 0 < A → ∀ L : ℝ, Refined.Supply.Available d.unit G j A L
  pays : ∀ L : ℝ, 0 < L → ∀ A : ℝ, 1 ≤ A → ∀ a : Test Q c,
    Upper (3-Δ) A a.f → Removal.Pays d.unit G j a.f (vector j a) A L

theorem one (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (_hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (d : Scalar.Law Q c Δ) (hΔ : Δ ∈ Ioo (0:ℝ) 1) (a : Test Q c) :
    1 ≤ ‖a.wave‖ := by
  obtain ⟨_,hb,hl⟩ := id hQ
  obtain ⟨A,_,ha⟩ := Cross.bound a Δ
  have hx : MemLp (fun z => exp (Level.reading d.unit a.f z)) 2 Q.toMeasure :=
    a.finite.ae_eq ((reading_ae d.unit _).symm.fun_comp exp)
  have he := (Fast.reads d a ha).one_le hν hS hb hl hn hΔ d.regular ha hx
  rw [expVector_congr hx a.finite (reading_ae d.unit _)] at he
  exact he

local notation "M" => placed (planeNet G.net) s
local notation "B" => M (ball 0 10)

theorem Supply.uniform [TopologicalSpace.SeparableSpace H] (h : Supply G j d)
    (hΔ : Δ ∈ Ioo (0:ℝ) 1) (hlo : 1/2 < Δ) (hnet : Seamless (planeNet G.net))
    (hcir : Corner.Circles G) (hdet : Read.Dyadic.Regional G) (hΩ : ‖G.vacuum‖ = 1)
    (hs : 0 < s) (hA : 1 ≤ A) (a : ℕ → Test Q c) (hh : ∀ n, Upper (3-Δ) A (a n).f)
    {D : ℝ} (hv : ∀ n, Fast.Ready B G.vacuum (vector j (a n)) D) :
    Passage.Uniform M G.vacuum (fun n => vector j (a n)) := by
  have hA' := zero_lt_one.trans_le hA
  obtain ⟨q,hq⟩ := Removal.select hlo hΔ.2
  obtain ⟨C,B',h₁,h₂,h₃⟩ := Passage.exterior_family hΔ d.regular hq
    (F := fun n => ⇑(a n).f) hh hA' hs (h.available A hA' (s*6))
    (x := fun n => vector j (a n)) (fun n => h.pays _ (by positivity) A hA _ (hh n))
  have hd := (Read.Dyadic.detects hnet hcir hdet).placed hs
  exact Passage.decay (hnet.placed hs) hd hΩ h₃
    (Passage.residual (hnet.placed hs) hΩ (fun n => (hv n).unit)
      (fun _ h => Residual.budget hnet hcir hdet hs h) (fun n => (hv n).prepares)
      (mul_nonneg (by norm_num) (zero_le_one.trans (hv 0).one)) h₁ hq.one)
    h₂ h₁ hq.one (by linarith only [hq.low,hΔ.2])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Arc
end
