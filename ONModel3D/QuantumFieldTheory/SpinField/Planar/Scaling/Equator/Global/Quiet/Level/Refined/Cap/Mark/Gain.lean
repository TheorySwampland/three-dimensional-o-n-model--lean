module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Mark.Energy
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The even restriction estimate controls the linear contribution to every local charge. -/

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

theorem gain (f : Charts M Ω U K q) (hb : 0 < b) (hA : 0 ≤ A)
    (h : Dyadic.Small n s R N S₀ T) (hs : 0 < s) (hs' : 100*s ≤ b)
    (hp : ∀ z ∈ N ∪ S₀ ∪ T, dist z w ≤ 40*s)
    (g : Growth (M (ball w (100*s))) Ω (M N) (M T) (M S₀) (Piece.amount A s) 30)
    (hx : ‖x‖ = 1) (hα : ‖α‖ ≤ 1/2)
    (hm : ∀ (u : Cyclic (M (ball w b)) Ω) (v : Cyclic (M (ball w b)).commutant Ω),
      Data u v K x C) :
    |charge M (direction (Ω + α • x)) Ω N S₀ T| ≤ 4 * (Pass.coefficient A s *
      ((‖Scalar.center Ω U‖ * C) * ((100/b)*s)^q) + |charge M x Ω N S₀ T|) := by
  obtain ⟨_,_,_,_,_,_,_,⟨a⟩⟩ := f.all w b hb
  obtain ⟨⟨z,_,hz⟩,l,hl,hn,he⟩ := hm a.base.cyclic a.base.dual
  have ht : 100/b*s ∈ Ioc (0:ℝ) 1 := by
    rw [div_mul_eq_mul_div]
    exact ⟨by positivity,(div_le_one hb).mpr hs'⟩
  have he' : 100/b*s*b = 100*s := by rw [div_mul_eq_mul_div,div_mul_cancel₀ _ hb.ne']
  obtain ⟨r,_⟩ := a.shared _ ht
  rw [he'] at r
  have hi := f.seamless.planar.isotone (ball_subset_ball (x := w) hs')
  have hh : ‖Scalar.center Ω U (Nest.restrict hi r.cyclic r.dual a.base.cyclic a.base.dual l)‖ ≤
      ‖Scalar.center Ω U l‖ * (100/b*s)^q := by
    rw [← Nest.center hi _ _ _ _ (f.motion _) (f.motion _) f.fixed]
    suffices ∀ d, d = 100/b*s*b → ∀ (hi : M (ball w d) ≤ M (ball w b))
        (r : Cyclic (M (ball w d)) Ω) (t : Cyclic (M (ball w d)).commutant Ω),
        ‖Nest.restrict hi r t a.base.cyclic a.base.dual (Scalar.center Ω U l)‖ ≤
          ‖Scalar.center Ω U l‖ * (100/b*s)^q from this _ he'.symm hi _ _
    rintro _ rfl hi r t
    exact Nest.gain f hb ht hi r t a.base.cyclic a.base.dual hl
  have hv := f.vacuum
  obtain ⟨ht',hj,hx'⟩ := Piece.relation f.seamless h hp hs hx hv
  obtain ⟨y,hy,hy'⟩ := Match.conditional r.cyclic r.dual hv g
    (by unfold Piece.amount; positivity) ht' hj
  have hf (x : H) (hn : ‖x‖ = 1) : fee (M N) (M T) (M S₀) Ω (U x) =
      fee (M N) (M T) (M S₀) Ω x := by
    have hf : Decay.Flip M Ω x (U x) := ⟨U,f.fixed,rfl,f.motion⟩
    have h₁ := (Piece.relation f.seamless h hp hs hn hv).2.2
    rw [← hf.charge hn,(Piece.relation f.seamless h hp hs ((U.norm_map _).trans hn) hv).2.2] at h₁
    exact sub_left_inj.mp h₁
  have hu := norm_direction (norm_pos_iff.mp ((by norm_num : (0:ℝ)<1/2).trans_le (lower hv hx hα)))
  rw [(Piece.relation f.seamless h hp hs hu hv).2.2,hx']
  refine (energy hv f.fixed (f.motion _) hx hα hy' hf
    ((Nest.read hi r.cyclic r.dual _ _ _).pairs hz) (drop hi r.cyclic r.dual he)).trans ?_
  exact mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul hy
    (hh.trans (mul_le_mul_of_nonneg_right (((Scalar.center Ω U).le_opNorm l).trans
      (mul_le_mul_of_nonneg_left hn (norm_nonneg _))) (by positivity)))
    (norm_nonneg _) (Pass.positive hA s)) _) (by norm_num)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Mark
end
