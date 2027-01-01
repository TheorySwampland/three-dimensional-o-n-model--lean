module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Mark.Gain
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Pass the power-law charge bound from a family of sources to all its vacuum perturbations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Mark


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
    {d : Scalar.Law Q c Δ} {a b : Test Q c} {w : ℂ}

open Metric
open Fast (vector)
open Scalar (generators generated Acts)
open Cap.Cross (Leg)
open Disk (pole circle_pos)

variable {B D : VonNeumannAlgebra H} {Ω x z : H} {V : Motion H} {K : Submodule ℂ H} {C : ℝ}
    {u : Cyclic B Ω} {v : Cyclic B.commutant Ω}
local notation "L" => generated (generators j c)

open Quarter (Pairs test)
open Read.Mix (direction norm_direction)
open scoped ComplexConjugate
variable {r : Cyclic D Ω} {t : Cyclic D.commutant Ω} {l y : H} {α : ℂ}

variable [TopologicalSpace.SeparableSpace H] {M : Set ℂ → VonNeumannAlgebra H}
    {N S₀ T : Set ℂ} {q b : ℝ} {n : ℕ}
open Section (charge)
open Refined.Blend (Growth fee)
open Cap.Reservoir (Charts)

def trial (Ω : H) (α : ℂ) (x : H) := direction (Ω + α • x)

theorem uniform (f : Charts M Ω U K q) (hb : 0 < b) (hα : ‖α‖ ≤ 1/2)
    (hd : Read.Dyadic.Detects M Ω) {X : ℕ → H} (hx : ∀ i, ‖X i‖ = 1)
    (h : Passage.Uniform M Ω X)
    (hm : ∀ w : ℂ, ‖w‖ ≤ 6 → ∀ i, ∀ (u : Cyclic (M (ball w b)) Ω)
      (v : Cyclic (M (ball w b)).commutant Ω), Data u v K (X i) C) :
    Passage.Uniform M Ω (trial Ω α ∘ X) := by
  intro n R hR
  obtain ⟨A,hA,hg⟩ := Piece.growth f.seamless hd n hR
  obtain ⟨P,γ,hP,hγ,hp⟩ := Reservoir.power hA f.lower hb
  obtain ⟨D,δ,hD,hδ,hh⟩ := h n R hR
  let a := ‖Scalar.center Ω U‖ * |C|
  have ha : 0 ≤ a := by unfold a; positivity
  refine ⟨4 * (a * P + D),min γ δ,by positivity,lt_min hγ hδ,?_⟩
  filter_upwards [self_mem_nhdsWithin,hg,hp,hh,Ioo_mem_nhdsGT (show (0:ℝ) < min (b/100) 1 by
    positivity)] with s hs h₁ h₂ h₃ hs' N S T g i
  change 0 < s at hs
  obtain ⟨h₄,h₅⟩ := lt_min_iff.mp hs'.2
  have hw : ∃ w : ℂ, ‖w‖ ≤ 6 ∧ ∀ z ∈ N ∪ S ∪ T, dist z w ≤ 40*s := by
    rcases (N ∪ S ∪ T).eq_empty_or_nonempty with he | ⟨w,hw⟩
    · exact ⟨0,by simp,by simp [he]⟩
    exact ⟨w,by simpa using (mem_ball.mp (g.inside hw)).le,fun z hz => g.size z hz _ hw⟩
  obtain ⟨w,hw,he⟩ := hw
  have hu : Pass.coefficient A s * ((‖Scalar.center Ω U‖ * C) * ((100/b)*s)^q) ≤
      a * Dyadic.cost P γ s :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_abs_self C) (norm_nonneg _)) (by positivity))
      (Pass.positive hA s)).trans (h₂ a ha)
  refine (gain f hb hA g hs (by linarith only [h₄]) he (h₁ _ _ _ g _ he) (hx i) hα
    (hm w hw i)).trans ((mul_le_mul_of_nonneg_left (add_le_add hu (h₃ _ _ _ g i))
      (by norm_num : (0:ℝ) ≤ 4)).trans ?_)
  have hk (D ε : ℝ) (hD : 0 < D) (hv : min γ δ ≤ ε) :
      Dyadic.cost D ε s ≤ Dyadic.cost D (min γ δ) s :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hs h₅.le hv) hD.le) hs.le
  refine (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left
    (hk _ _ hP (min_le_left _ _)) ha) (hk _ _ hD (min_le_right _ _)))
      (by norm_num : (0:ℝ) ≤ 4)).trans_eq ?_
  unfold Dyadic.cost
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Mark
end
