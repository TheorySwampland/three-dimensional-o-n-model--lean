module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Edge.Pole
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Edge.Limit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Invert.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation.Physical
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Disk.Arm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Uniform vacuum cost for two adjacent wings on the critical disk; no lower bound on the angle between the endpoints is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Edge

open Filter Metric Set
open Complex (I)
open UniqueCFT.Geometry.Pulse (above)
open scoped ComplexConjugate Topology ENNReal
open Corner Corner.Thin
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Sweep (PlanarMap PlanarRigid)
open UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open UniqueCFT.Geometry.Wedge (conjugate conjugate_mul)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {P Q Z : Set ℂ} {C c h : ℝ}

theorem wings (N : Network G) (hs : RateStraight G) : Wings G := by
  intro C c hC hc
  have he := wedge N hs (a := c/8) (b := 4/c) (C := 8*C)
    (by positivity) (by positivity) (by positivity)
  filter_upwards [he,Ioo_mem_nhdsGT (by positivity : 0 < 1/16/C)] with h ht hh
  have hu := mul_pos hC hh.1
  have hd : C*h ≤ 1/16 := ((lt_div_iff₀' hC).mp hh.2).le
  have hw : C*h < 1 := hd.trans_lt (by norm_num)
  intro p q hp hq hn P Q Z d
  rw [Metric.mem_sphere,dist_zero_right] at hp hq
  have hy : p ∉ Q := pole_missed (q := q) hp hu.le hw d.second
    (fun _ hz => (d.extra hz).elim (fun h => h.1) (fun h => h.1))
  have hz : p ∉ Z := pole_missed (q := q) hp hu.le hw d.test (fun _ hz => (d.probe hz.1).1)
  let f := offset p
  have hc' : Continuous f := continuous_id.add continuous_const
  have hm : Moves G f := by
    have ha : shift 1 1 p = f := by funext; simp [shift,f,offset]
    rw [← ha]
    exact fun {_ _ _} => N.move 1 one_pos p
  have ho {A : Set ℂ} (hA : IsOpen A) (hn : p ∉ A) : IsOpen (Corner.flip ⁻¹' (f ⁻¹' A)) :=
    isOpen_flip (hA.preimage hc') (by simpa only [mem_preimage,f,offset,zero_add] using hn)
  have hn₀ {A : Set ℂ} (hA : p ∉ A) : 0 ∉ f ⁻¹' A := by
    simpa only [mem_preimage,f,offset,zero_add] using hA
  have hp' : p ∉ P := fun h => hy (d.mono h)
  have hu' : Continuous (unroll p q hp) := shift_continuous _ _ _
  have hu₀ : Moves G (unroll p q hp) := N.move _ (inv_pos.mpr (dist_pos.mpr hn)) _
  let F := fun z => f (Corner.flip (unroll p q hp z))
  have hf (z : ℂ) : develop p q (F z) = z := unroll_eq hp hn z
  have hOp {A : Set ℂ} (hA : IsOpen A) (hn : p ∉ A) : IsOpen (F ⁻¹' A) :=
    (ho hA hn).preimage hu'
  have eq : fare G P Q Z = fare G (F ⁻¹' P) (F ⁻¹' Q) (F ⁻¹' Z) :=
    (hm d.first d.second d.test).trans ((moves_flip N.circles N.unit
      (d.first.preimage hc') (d.second.preimage hc') (d.test.preimage hc')
      (hn₀ hp') (hn₀ hy) (hn₀ hz)).trans (hu₀ (ho d.first hp') (ho d.second hy) (ho d.test hz)))
  change fare G P Q Z ≤ _
  rw [eq]
  have hx : Changes (ball 0 1) (first p q C c h) (second p q C h \ {p}) P Q Z := by
    refine ⟨d.first,d.second,d.test,d.mono,d.apart,?_,?_,d.change,?_⟩
    · intro z hz'
      refine (d.fixed hz').imp_right fun h => ⟨h,fun he => ?_⟩
      have h' : p ∈ ball (0:ℂ) 1 := (mem_singleton_iff.mp he) ▸ hz'.1
      exact (mem_ball_zero_iff.mp h').ne hp
    · intro z hz'
      exact (d.extra hz').imp_right fun h => ⟨h,fun he => hy ((mem_singleton_iff.mp he) ▸ hz'.1)⟩
    · exact fun z hz' => ⟨d.probe hz',fun he => hz ((mem_singleton_iff.mp he) ▸ hz')⟩
  have hd' := Corner.Chart.pull F hx (hOp d.first hp') (hOp d.second hy) (hOp d.test hz)
  have hv : F ⁻¹' ball 0 1 = above 0 := by
    ext z
    rw [mem_preimage,← develop_above hp hq hn,hf]
  rw [hv] at hd'
  rw [mul_assoc] at ht
  refine ht _ _ _ (hd'.enlarge ?_ ?_)
  · exact fun z hz' => (hf z) ▸ wing_first hp hq hn hu.le hd hc hh.1 hz'
  · exact fun z hz' => (hf z) ▸ wing_second hp hq hn hu.le hd hz'.1 hz'.2

open Critical Critical.Interaction MeasureTheory NonGaussian
open Equator.Loop.Time Rigid.Special.Axis

theorem physical {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {P : FieldLaw 2}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0) :
    OnSource hν hS hp P (fun G _ _ _ => Wings G) := by
  intro hP Δ hs hc t ht hl hn U hu W hW ρ hρ x X r ha G K hD hY
  have hG := Corner.circles hν hS hp hP Δ hs hc t ht hl hn U hu W hW ρ hρ x X r K hD hY
  let q := MagneticNet.Disk.source hν hS ha hl hn hu hW ht (fun n => Real.exp_neg (t n)) K
  let : TopologicalSpace.SeparableSpace
      (Light.Plane.Hilbert hν (Light.Plane.nested_le U hW) (ht.mono_left hu)) :=
    Recovery.Plane.Physical.separable hν hS ha hl hn hu hW ht fun n => Real.exp_neg (t n)
  exact wings ⟨q.unit,hG,q.rigid,Dilation.physical_planar hν hS ha hl hn hu hW ht
    (fun n => Real.exp_neg (t n)) K hD hY⟩
    (straight_rate q hν (ht.mono_left hu) (Light.Plane.nested_le U hW))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Edge
end
