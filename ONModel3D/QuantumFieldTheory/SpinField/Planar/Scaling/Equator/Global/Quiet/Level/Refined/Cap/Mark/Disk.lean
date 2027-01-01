module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Mark.Circle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Uniform small-disk matching for both the diagonal and the linear term of a compact magnetic probe. -/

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

theorem disk (hΔ : Δ ∈ Ioo (0:ℝ) 1) (g : Placement G j U d k) (h : Cross.Full g.half)
    (hR : 0 < R) (hA : 0 < A) (N : ℝ) :
    ∃ C : ℝ, ∀ (w : ℂ), ‖w‖ ≤ N → ∀ a : Test Q c, Upper (3-Δ) A a.f →
      Focus.Outside R (Relocate.moved w a.f) →
      ∀ (r : Cyclic (planeNet G.net (ball w R)) G.vacuum)
        (t : Cyclic (planeNet G.net (ball w R)).commutant G.vacuum),
        Data r t L (j a.wave) C := by
  obtain ⟨E,hE,he⟩ := upper d hΔ hR hA N
  refine ⟨Quarter.bound (E*prepareScale Δ),fun w hw a ha ho r t => ?_⟩
  obtain ⟨f,hf,hm,hj⟩ := g.translate w R
  obtain ⟨l,hl,hn,hi⟩ := Disk.Covers.inverse g.invert hR
  have hu := Scalar.translation k g.sign hf c d.conformal w hj
  have hv := Scalar.inversion k g.sign hl d (pole R) (circle_pos hR) hi
  have hh : conjugate f⁻¹ (planeNet G.net (ball w R)) = planeNet G.net (ball 0 R) := by
    rw [← hm,UniqueCFT.Geometry.Wedge.conjugate_inv]
  let e := g.half.moved hv.inverse (by rw [← hn,UniqueCFT.Geometry.Wedge.conjugate_inv] :
    conjugate l⁻¹ (G.net.cut 0) = planeNet G.net (ball 0 R))
  apply pull (u := e.cyclic) (v := e.dual) r t hh hu.inverse
  apply pull (u := G.base.1) (v := G.base.2) e.cyclic e.dual hn hv
  have hx : f⁻¹ (j a.wave) = j (a.offset d.conformal w).wave := by
    apply f.symm_apply_eq.mpr
    rw [hj,Scalar.Test.offset_wave,Keeps.act_symm]
  have hy : l (f⁻¹ (j a.wave)) = j (inverted d a w hR).wave := by
    rw [hx,hi,inverted,← Scalar.Test.circle_wave]
    rfl
  rw [hy]
  have hp' := good d hR ho
  let b := inverted d a w hR
  have hb := h (b.turn d.tilts hp') (b.upright d.tilts hp')
  rw [b.back] at hb
  refine ⟨hb,_,Scalar.basic ⟨b.turn d.tilts hp',rfl⟩,?_,turn (d := d) g.angular hp'⟩
  rw [j.norm_map]
  exact bound d hΔ (he w hw a ha hp') hE

theorem local_disk (hΔ : Δ ∈ Ioo (0:ℝ) 1) (g : Placement G j U d k) (h : Cross.Full g.half)
    (hs : 0 < s) (hR : 0 < R) (hA : 0 < A) :
    let M := placed (planeNet G.net) s
    ∃ C : ℝ, ∀ (w : ℂ), ‖w‖ ≤ 6 → ∀ a : Test Q c, Upper (3-Δ) A a.f →
      (∀ x, a.f x ≠ 0 → 4*(s*R) ≤ x 0) →
      ∀ (r : Cyclic (M (ball w R)) G.vacuum) (t : Cyclic (M (ball w R)).commutant G.vacuum),
        Data r t L (j a.wave) C := by
  obtain ⟨D,hd⟩ := disk hΔ g h (mul_pos hs hR) hA (s*6)
  refine ⟨D,fun w hw a ha he => ?_⟩
  rw [Scalar.position hs]
  refine hd _ ?_ a ha ?_
  · rw [norm_smul,Real.norm_of_nonneg hs.le]
    exact mul_le_mul_of_nonneg_left hw hs.le
  intro y _ hy
  have hh := he _ hy
  change 4*(s*R) ≤ y 0 + 0 at hh
  have hl := (norm_le_pi_norm (y-planeLift (pole (s*R))) 0).trans (Collision.norm_le_radius _)
  change ‖y 0 - 0‖ ≤ _ at hl
  rw [sub_zero,norm_eq_abs] at hl
  exact (by simpa using hh : 4*(s*R) ≤ y 0).trans ((le_abs_self _).trans hl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Mark
end
