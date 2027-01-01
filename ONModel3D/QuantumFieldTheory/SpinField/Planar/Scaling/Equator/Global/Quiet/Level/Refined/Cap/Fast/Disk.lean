module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Fast.Half
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Cross.Wave
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A spatial translation places the target disk in the half-plane. Its cost is uniform over the path of compact tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Fast


open Critical Filter MeasureTheory Set Real
open NonGaussian (betaChi)
open QFTInfra.Foundation (Point)
open Planar.Recovery.Plane (space future)
open UniqueCFT.Modular
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Geometry.Wedge (Motion conjugate conjugate_commutant mem_conjugate)
open scoped Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Q : FieldLaw 2} {M N : VonNeumannAlgebra H} {j : space Q →ₗᵢ[ℂ] H}
    {Ω x y : H} {hM : Cyclic M Ω} {hM' : Cyclic M.commutant Ω}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {m : MomentFamily 2} {hm : RepresentsMoments Q m} {c Δ A s R : ℝ}
    {F : Point 2 → ℝ} {X : Lp ℝ 2 Q.toMeasure}
    {G : Ground H} {U : Motion H} {k : Keeps Q Level.Even.Sign.antipode}

open Metric
open Planar.Recovery.Plane.Footprint (planeLift)
open UniqueCFT.Geometry.Pulse (above)
open Scalar (Placement)

def vector (j : space Q →ₗᵢ[ℂ] H) (a : Scalar.Test Q c) :=
  j (((‖a.wave‖⁻¹:ℝ):ℂ) • a.wave)

theorem reads (d : Scalar.Law Q c Δ) (a : Scalar.Test Q c) (h : Upper (3-Δ) A a.f) :
    DensityReads d.unit (future.indicator ⇑a.f) (Level.reading d.unit a.f) := by
  refine ⟨A,fun _ => a.f,⟨fun _ => a.window,fun _ => h.le,fun x => ?_⟩,tendsto_const_nhds⟩
  have he : future.indicator ⇑a.f x = a.f x := by
    by_cases hx : x ∈ future
    · rw [indicator_of_mem hx]
    rw [indicator_of_notMem hx]
    exact (not_ne_iff.mp (fun h₁ => hx (a.upper _ (subset_closure h₁)))).symm
  rw [he]
  exact tendsto_const_nhds

theorem disk (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)
    (hn : Q.toMeasure ≠ Measure.dirac (0 : Field 2))
    (d : Scalar.Law Q c Δ) (hΔ : Δ ∈ Ioo (0:ℝ) 1)
    (g : Placement G j U d k) (hnet : Seamless (planeNet G.net))
    (hact : Fan.Acts (G.net.cut 0) j hm c)
    (hA : 0 < A) (hs : s ∈ Ioc (0:ℝ) 1) (R : ℝ) :
    ∃ C : ℝ, ∀ a : Scalar.Test Q c, Upper (3-Δ) A a.f →
      (∀ x ∈ tsupport ⇑a.f, s*((x 2+R)/x 0) ≤ 1) →
      Ready (planeNet G.net (ball 0 R)) G.vacuum (vector j a) C := by
  let w : ℂ := ⟨0,R⟩
  obtain ⟨v,hv,hM,hj⟩ := g.translate w R
  have hi : conjugate v (planeNet G.net (ball 0 R)) ≤ G.net.cut 0 := by
    rw [hM,Disk.cut_plane]
    refine hnet.planar.isotone ?_
    intro z hz
    have hh := (Complex.abs_im_le_norm (z-w)).trans_lt (mem_ball_iff_norm.mp hz)
    rw [Complex.sub_im] at hh
    change 0 < z.im
    have h₁ := (abs_lt.mp hh).1
    change -R < z.im-R at h₁
    linarith only [h₁]
  let A' := Relocate.coefficient ‖-w‖ A (3-Δ)
  refine ⟨slope s (A'*prepareScale Δ)+1,fun a ha he => ?_⟩
  let b := a.offset d.conformal (-w)
  have hb : Upper (3-Δ) A' b.f := by
    have eq : ⇑b.f = Relocate.moved (-w) a.f := funext fun x => Relocate.shift_apply ..
    rw [eq]
    exact Relocate.upper le_rfl (by linarith only [hΔ.2]) ha hA.le
  have h₁ : ∀ x, b.f x ≠ 0 → s*(x 2/x 0) ≤ 1 := by
    intro x hx
    have hh := he _ (a.shifted_support (w := -w) (x := x) (subset_closure hx))
    change s*((x 2+(-w).im+R)/(x 0+0)) ≤ 1 at hh
    rwa [Complex.neg_im,show w.im = R by rfl,neg_add_cancel_right,add_zero] at hh
  have hx : MemLp (fun z => exp (Level.reading d.unit b.f z)) 2 Q.toMeasure :=
    b.finite.ae_eq ((reading_ae d.unit _).symm.fun_comp exp)
  have hΩ : ‖G.vacuum‖ ≤ 1 := by rw [← g.unit,j.norm_map,Planar.Recovery.Plane.norm_vacuum]
  have h₂ := half hν hS hp hQ hn hΔ d.regular hΩ g.unit g.angular hact hb
    (by unfold A' Relocate.coefficient; positivity) (reads d b hb) hx hs h₁
  rw [fieldSource,expVector_congr hx b.finite (reading_ae d.unit _)] at h₂
  have heq : (Disk.shiftKeeps d.conformal w).act a.wave = b.wave := by
    have ht : (b.offset d.conformal w).wave = a.wave := by
      simpa using a.twice d.conformal (-w)
    rw [b.offset_wave] at ht
    rw [← ht,Keeps.act_symm]
  refine Ready.transport v hv hi ?_ h₂
  rw [vector,hj,map_smul,heq,← (Disk.shiftKeeps d.conformal w).act.norm_map a.wave,heq]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Fast
end
