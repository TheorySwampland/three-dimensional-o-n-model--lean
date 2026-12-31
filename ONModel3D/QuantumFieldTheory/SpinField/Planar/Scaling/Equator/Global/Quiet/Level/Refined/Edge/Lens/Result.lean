module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Edge.Lens.Orient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Edge.Depth
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Invert.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Dilation.Physical
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Disk.Arm
import Mathlib.Tactic.Positivity

/-! A small inside crossing angle and a power-law buffer suffice for the vacuum lens estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Edge

open Filter Metric Set
open Complex (I)
open Corner Corner.Thin
open scoped ComplexConjugate ENNReal Topology
open UniqueCFT.Entropy.PulseWord.Algebra (chargeAt)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Geometry.Pulse (above)

variable {a b p q z : ℂ} {r s c C h : ℝ}

open UniqueCFT.Modular

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {P Q Z : Set ℂ}

namespace Lens

theorem oriented (N : Network G) (hc : 0 < c) (hh : 0 < h) (ht : h ≤ 1)
    (hw : rise c C*h ≤ 1) (hs : Cap G c C h)
    (hpa : dist p a = r) (hpb : dist p b = s) (hqa : dist q a = r) (hqb : dist q b = s)
    (hd : dist p q ∈ Icc (c*h) (C*h)) (hr : r ∈ Icc c C) (hs' : s ∈ Icc c C)
    (he : dist a b ≤ r+s-c) (ho : 0 ≤ (turn p a b).im)
    (d : Changes (ball a r) (lensTip a b p q r s h) (ball b s \ ball a r) P Q Z) :
    fare G P Q Z ≤ ENNReal.ofReal (h ^ ((5:ℝ)/4)) := by
  have ha := dist_pos.mp (lt_of_lt_of_eq (hc.trans_le hr.1) hpa.symm)
  have hn := dist_pos.mp ((mul_pos hc hh).trans_le hd.1)
  have hu := angle hpa hpb hqa hqb hn hc hh hr hs' he hd.2 hw ho
  have hp₁ : p ∉ ball a r := by simp [mem_ball,hpa]
  have hp₂ : p ∉ ball b s := by simp [mem_ball,hpb]
  have hQ : p ∉ Q := fun h => (d.extra ⟨h,hp₁⟩).elim
    (fun hx => hp₁ hx.1.1) (fun hx => hp₂ hx.1)
  have hZ : p ∉ Z := fun h => hp₂ (d.probe h).1
  obtain ⟨hx,hf⟩ := pull N ha d hQ hZ q
  have hy : away a p q ⁻¹' ball a r = above 0 := by
    ext z
    rw [mem_preimage,← faces hpa hqa hn,recover ha]
    rfl
  rw [hy] at hx
  rw [hf]
  refine hs _ _ _ (hx.enlarge ?_ ?_)
  · exact fun z hz => (recover ha q z) ▸ positive hpa hpb hqa hqb hc hh ht hr hd.1 hu hz
  exact fun z hz => (recover ha q z) ▸ negative hpa hpb hqa hqb hn (hc.trans_le hr.1) hu hz

end Lens

theorem lenses (N : Network G) (hs : RateStraight G) : Lens G := by
  intro c C hc hC
  have ha : 0 < Lens.narrow c C := by unfold Lens.narrow; positivity
  have hb : 0 < Lens.wide c C := by unfold Lens.wide; positivity
  have hw : 0 < Lens.rise c C := by unfold Lens.rise; positivity
  filter_upwards [power_wedge N hs (by decide : 0 < 15) ha hb hw,
    Ioo_mem_nhdsGT (by positivity : 0 < 1/Lens.rise c C),
    Ioo_mem_nhdsGT (by norm_num : (0:ℝ) < 1)] with h ht hh hl
  have hv := ((lt_div_iff₀' hw).mp hh.2).le
  intro p q a b r s hpa hpb hqa hqb hd hr hs' he P Q Z d
  rw [mem_sphere] at hpa hpb hqa hqb
  rcases le_total 0 (Lens.turn p a b).im with ho|ho
  · exact Lens.oriented N hc hh.1 hl.2.le hv ht hpa hpb hqa hqb hd hr hs' he ho d
  have hn := dist_pos.mp ((mul_pos hc hh.1).trans_le hd.1)
  rw [dist_comm] at hd
  refine Lens.oriented N hc hh.1 hl.2.le hv ht hqa hqb hpa hpb hd hr hs' he ?_ ?_
  · rw [Lens.swap hpa hpb hqa hqb hn]
    exact neg_nonneg.mpr ho
  simpa only [lensTip,min_comm (dist _ q)] using d

open Critical Critical.Interaction MeasureTheory NonGaussian
open Equator.Loop.Time Rigid.Special.Axis

theorem physical_lens {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {P : FieldLaw 2}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0) :
    OnSource hν hS hp P (fun G _ _ _ => Lens G) := by
  intro hP Δ hs hc t ht hl hn U hu W hW ρ hρ x X r ha G K hD hY
  have hG := Corner.circles hν hS hp hP Δ hs hc t ht hl hn U hu W hW ρ hρ x X r K hD hY
  let q := MagneticNet.Disk.source hν hS ha hl hn hu hW ht (fun n => Real.exp_neg (t n)) K
  let : TopologicalSpace.SeparableSpace
      (Light.Plane.Hilbert hν (Light.Plane.nested_le U hW) (ht.mono_left hu)) :=
    Recovery.Plane.Physical.separable hν hS ha hl hn hu hW ht fun n => Real.exp_neg (t n)
  exact lenses ⟨q.unit,hG,q.rigid,Dilation.physical_planar hν hS ha hl hn hu hW ht
    (fun n => Real.exp_neg (t n)) K hD hY⟩
    (straight_rate q hν (ht.mono_left hu) (Light.Plane.nested_le U hW))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Edge
end
