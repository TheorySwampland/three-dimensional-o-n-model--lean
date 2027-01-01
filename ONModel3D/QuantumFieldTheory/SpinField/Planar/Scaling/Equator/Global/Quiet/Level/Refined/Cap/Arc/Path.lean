module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Arc.Supply
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Both the exterior estimates and the rapid preparations hold on a common neighborhood of every admissible angle. -/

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

local notation "M" => placed (planeNet G.net) s
local notation "B" => M (ball 0 6)
local notation "L" => Scalar.generated (Scalar.generators j c)

def path (j : space Q →ₗᵢ[ℂ] H) (b : Test Q c) (d : Scalar.Law Q c Δ) (w : ℂ) (θ : ℝ) :=
  vector j (point b d w θ)

variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hΔ : Δ ∈ Ioo (0:ℝ) 1) (g : Placement G j U d k)

include hν hS hp hQ hn hΔ g

theorem path_analytic (w : ℂ) (h : b.Good θ) (hθ : θ ∈ Ioo 0 π) :
    AnalyticAt ℝ (path j b d w) θ := by
  have hh := analytic (w := w) g h hθ
  have hp' := zero_lt_one.trans_le (one hν hS hp hQ hn d hΔ (point b d w θ))
  refine (normalize hh (by rwa [j.norm_map])).congr (.of_forall fun t => ?_)
  simp only [path,vector,j.norm_map,map_smul]

theorem regular [TopologicalSpace.SeparableSpace H] (h : Supply G j d) (hlo : 1/2 < Δ)
    (hnet : Seamless (planeNet G.net)) (hcir : Corner.Circles G)
    (hdet : Read.Dyadic.Regional G) (hΩ : ‖G.vacuum‖ = 1)
    (hs : 0 < s) (w : ℂ) (hb : b.Good θ) :
    ∃ V ∈ 𝓝 θ, Survey.Uniform M G.vacuum (path j b d w) V ∧
      ∃ C : ℝ, ∀ u ∈ V, Fast.Ready B G.vacuum (path j b d w u) C := by
  obtain ⟨η,hη,he⟩ := gap hb d (s*10) w
  obtain ⟨A,hA,hb'⟩ := bound b d w hΔ
  obtain ⟨_,_,hact⟩ := h.action
  let A' := A+1
  have hA' : 1 ≤ A' := le_add_of_nonneg_left hA.le
  obtain ⟨C,hC⟩ := Fast.disk hν hS hp hQ hn d hΔ g hnet hact
    (zero_lt_one.trans_le hA') hη (s*10)
  let V := {u : ℝ | b.Good u ∧ ∀ x ∈ tsupport ⇑(point b d w u).f,
    η*((x 2+s*10)/x 0) ≤ 1}
  have hv : V ∈ 𝓝 θ := (near hb).and he
  have hu (u : ℝ) (hu : u ∈ V) : Upper (3-Δ) A' (point b d w u).f := by
    have hl := hb' u hu.1
    exact ⟨hl.smooth,hl.nonneg,fun x => (hl.le _).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) (Sphere.weight_pos _ x).le)⟩
  have hh (u : ℝ) (h₁ : u ∈ V) : Fast.Ready (M (ball 0 10)) G.vacuum (path j b d w u) C := by
    rw [Scalar.position hs,smul_zero]
    exact hC _ (hu _ h₁) h₁.2
  refine ⟨V,hv,?_,C,fun u h₁ => ?_⟩
  · intro f hf
    exact h.uniform hΔ hlo hnet hcir hdet hΩ hs hA' (fun n => point b d w (f n))
      (fun n => hu _ (hf n)) (fun n => hh _ (hf n))
  have hr := hh u h₁
  refine ⟨hr.one,hr.unit,fun r h₂ => ?_⟩
  obtain ⟨Y,hY⟩ := hr.fit r h₂
  have hi : B ≤ M (ball 0 10) :=
    (hnet.placed hs).planar.isotone (ball_subset_ball (by norm_num))
  exact ⟨Y,UniqueCFT.Entropy.PulseWord.Algebra.anti hi hY.remote,hY.norm,hY.unit,hY.error⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Arc
end
