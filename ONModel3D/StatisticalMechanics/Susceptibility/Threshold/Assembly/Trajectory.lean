module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Orbit.Scale
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Projection.Maximum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Compact
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed
import Mathlib.Order.Filter.AtTopBot.Finite

/-! Select both ends from one sequence of peaks. The inner dyadic depths
are selected from the limiting norm ratios. Only then do we select one
primary cluster on that end. On the other end all diverging levels up to
the same horizon approach the family of primary laws. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Assembly

open QuantumFieldTheory.SpinField Filter MeasureTheory
open Critical Critical.Interaction Planar.Scaling
open NonGaussian (betaChi)
open Equator.Rigid.Special (primaryLaws)
open Equator.Orbit (timeAct)
open Selection.Speed (spacing)
open Uniqueness (Realizes)
open Projection (State mesh dyadic rebase mesh_pos mesh_late)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {f : RealTest} {s n k : ℕ → ℕ}
    {Q : FieldLaw 2} {ρ τ b : ℝ}

def offset (j : ℕ) := Real.log ((2:ℝ)^j)

theorem late : Tendsto offset atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)

theorem reciprocal_spacing {m : ℕ} (hm : 0 < m) :
    spacing (Real.log m) = reciprocal m hm := Orbit.log_spacing hm

theorem base_pos (hs : ∀ i, 0 < s i) (n : ℕ → ℕ) (i : ℕ) : 0 < rebase s n i :=
  Nat.mul_pos (by positivity) (hs i)

theorem outer_spacing (hs : ∀ i, 0 < s i) (i j : ℕ) :
    spacing (Real.log (mesh s n i) + offset j) =
      reciprocal (4 * 2^j * rebase s n i) (Nat.mul_pos (by positivity) (base_pos hs n i)) := by
  have he : 4 * 2 ^ j * rebase s n i = mesh s n i * 2 ^ j := by
    unfold mesh rebase
    ring
  unfold offset
  have hl : Real.log ((mesh s n i:ℝ) * 2^j) = Real.log (mesh s n i) + Real.log ((2:ℝ)^j) :=
    Real.log_mul (Nat.cast_pos.mpr (mesh_pos (n := n) (hs i))).ne' (by positivity)
  rw [← hl, ← reciprocal_spacing]
  simp only [he,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]

theorem log_limit (h : Realizes ν S f (mesh s n) Q) :
    Tendsto ((law ν S (probeUnit ν S f) ∘ spacing) ∘ fun i => Real.log (mesh s n i))
      atTop (𝓝 Q) := by
  refine h.limit.1.congr fun i => ?_
  simp only [Function.comp_apply,reciprocal_spacing (h.pos i)]

theorem log_late (hs : Tendsto s atTop atTop) (n : ℕ → ℕ) :
    Tendsto (fun i => Real.log (mesh s n i)) atTop atTop :=
  Orbit.log_late (mesh_late hs n)

theorem mesh_law_limit (hs : ∀ i, 0 < s i) (h : Realizes ν S f (mesh s n) Q) :
    Tendsto (fun i => Orbit.mesh_law ν S f (rebase s n) (base_pos hs n) i 0) atTop
      (𝓝 Q) := by
  refine (log_limit h).congr fun i => ?_
  have he : mesh (rebase s n) (fun _ => 0) i = mesh s n i := by
    rw [mesh,pow_zero,mul_one,rebase,mesh,mul_assoc]
  rw [Function.comp_apply,Orbit.mesh_law_eq,he,Orbit.tick,Nat.cast_zero,mul_zero,add_zero]

structure Trajectory (ν : State) (hS : IsRawField S) (f : RealTest) (ρ τ : ℝ) where
  s : ℕ → ℕ
  n : ℕ → ℕ
  k : ℕ → ℕ
  A : ℕ → ℝ
  J : ℕ → ℕ
  Q : FieldLaw 2
  inner : FieldLaw 2
  pos : ∀ i, 0 < s i
  grow : Tendsto s atTop atTop
  peak : Orbit.Peak (dyadic ν s (fun i => Orbit.window ν hS f (pos i))) ((2:ℝ)^ρ) n
  inside : Orbit.Inside (dyadic ν s (fun i => Orbit.window ν hS f (pos i))) n ((2:ℝ)^τ) k A
  realizes : Realizes ν S f (mesh s n) Q
  primary : inner ∈ primaryLaws ν S f
  backward : Tendsto (fun j => timeAct f (-offset (k j)) Q) atTop (𝓝 inner)
  far : Tendsto J atTop atTop
  forward : Orbit.Approaches (Orbit.mesh_law ν S f (rebase s n) (base_pos pos n))
    J (primaryLaws ν S f)

private theorem select_realization (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hf : f ≠ 0) (hs : ∀ i, 0 < s i) (hg : Tendsto s atTop atTop)
    (n : ℕ → ℕ) :
    ∃ v : ℕ → ℕ, StrictMono v ∧ ∃ Q, Realizes ν S f (mesh (s ∘ v) (n ∘ v)) Q := by
  obtain ⟨l,hl,h⟩ := strictMono_subseq_of_tendsto_atTop (mesh_late hg n)
  have hp (i) : 0 < (mesh s n ∘ l) i := mesh_pos (n := n) (hs (l i))
  obtain ⟨j,Q,hj,hQ,_⟩ := probe_extract hν hS hf (vanishing_reciprocal h hp)
  exact ⟨l ∘ j,hl.comp hj,Q,h.comp hj,fun i => hp (j i),hQ⟩

set_option maxHeartbeats 500000 in
theorem select (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : f ≠ 0)
    (hreg : Response.Regular Response.Window.family b betaChi) (hb : 0 ≤ b)
    (hρ : 11/4 < ρ) (hr : ρ < 3) (hτ : ρ < τ) : Nonempty (Trajectory ν hS f ρ τ) := by
  obtain ⟨P,hP,s,hs⟩ := Orbit.initial hν hS hf
  obtain ⟨n,hp⟩ := Projection.window_peak hν hS hf hreg hb hP hs hρ hr
  obtain ⟨l,A,hl,hpeak,_,ha⟩ := hp.ratios
  obtain ⟨k,hk⟩ := hpeak.inside (Real.rpow_lt_rpow_of_exponent_lt one_lt_two hτ) ha
  have hg := hs.strict.tendsto_atTop.comp hl.tendsto_atTop
  obtain ⟨v,hv,Q,hQ⟩ := select_realization hν hS hf (s := s ∘ l) (fun i => hs.pos (l i)) hg (n ∘ l)
  have hpos (i : ℕ) : 0 < (s ∘ l ∘ v) i := hs.pos (l (v i))
  have hlate := hg.comp hv.tendsto_atTop
  obtain ⟨J,hJ,hout⟩ := Orbit.mesh_horizon hν hS hf
    (base_pos hpos (n ∘ l ∘ v)) (Projection.rebase_late hlate _)
    (mesh_law_limit hpos hQ)
  obtain ⟨P',hP',w,hw,hin⟩ := Orbit.extract_primary hν hS hf hQ.cluster
    (.inr (tendsto_neg_atTop_atBot.comp (late.comp hk.cofinal)))
  refine ⟨⟨s ∘ l ∘ v,n ∘ l ∘ v,k ∘ w,(A ∘ k) ∘ w,J,Q,P',hpos,
    hlate,hpeak.subseq hv.tendsto_atTop,?_,hQ,hP',hin,hJ,hout⟩⟩
  · exact ⟨hk.cofinal.comp hw.tendsto_atTop,fun j => hk.positive (w j),
      fun j => (hk.limit (w j)).comp hv.tendsto_atTop,
      fun j => (hk.height (w j)).comp hv.tendsto_atTop,
      fun j => hv.tendsto_atTop.eventually (hk.history (w j))⟩

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Assembly
end
