module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Aggregate

/-! # The signed packet of a reference pair with a joint potential -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward

open Critical NonGaussian MeasureTheory Filter Stress.Fixed
open Equator.Trace.Difference (delta spike pair thicken loop frame)
open Stress.Fixed.Construction.Displacement renaming step → axisStep

open Equator.Trace
open Equator.Trace.Source.Local (Supported samples pinned signed Probe trace_signed
  smear_pinned smear_circulation evaluate_signed)
open Tail (pairWeight nodes)

abbrev PairPotential := (Fin 2 → Site) → Difference.Tensor

def pairProbe (ν : ProbabilityMeasure (SpinConfiguration 2)) (a : Spacing) (D : Finset Site)
    (l : Fin 2 → Fin 2) (s : Spacing) (p : RealTest) (q : ℕ) (A : PairPotential)
    (M : ℕ) : Probe :=
  ∑ i, ∑ j, ∑ y ∈ box M, ∑ z ∈ D, signed D
    (pinned (samples ν a (fun _ => Tail.truncate s p)) (fun x =>
      Contact.retained q x * A x i j y) z) l ν i j y

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {r M q : ℕ}
    {a s : Spacing} {B : ℝ} {U : Discrete.Raw} {p : RealTest}
    {l : Fin 2 → Fin 2} {x : Fin 2 → Site} {D : Finset Site} {W : Discrete.Window 2}
    {A : PairPotential}

theorem trace_pairProbe : Probe.trace (pairProbe ν a D l s p q A M) = 0 := by
  simp only [pairProbe, Probe.trace_sum, trace_signed, Finset.sum_const_zero]

theorem pairProbe_term (hν : IsFreeBoundaryState betaChi ν)
    (hU : Construction.Mesh.Local ν U r B)
    (hs : Supported D (samples ν a (fun _ : Fin 2 => Tail.truncate s p))) (hq : 0 < q)
    (A : PairPotential) (l : Fin 2 → Fin 2) (i j : Fin 3) (y : Site) :
    ∑ x ∈ nodes ν a s p q, pairWeight ν a s p q x *
        (A x i j y * circulation ν U l x i j y) =
      ∑ z ∈ D, Probe.evaluate hU (signed D (pinned
        (samples ν a (fun _ => Tail.truncate s p)) (fun x =>
          Contact.retained q x * A x i j y) z) l ν i j y) := by
  let g (x : Fin 2 → Site) := Contact.retained q x * A x i j y
  let F (x : Fin 2 → Site) := circulation ν U l x i j y
  refine Eq.trans ?_ ((hs.full (fun x => g x * F x)).trans ((smear_pinned _ g F).trans ?_))
  · have he (x : Fin 2 → Site) : Source.Local.mass
        (samples ν a (fun _ => Tail.truncate s p)) x * (g x * F x) =
        pairWeight ν a s p q x * (A x i j y * circulation ν U l x i j y) := by
      change weight ν a (fun _ : Fin 2 => Tail.truncate s p) x * _ = _
      simp only [g,F,pairWeight]
      ring
    rw [tsum_congr he]
    symm
    refine tsum_eq_sum fun x hx => ?_
    have hz : pairWeight ν a s p q x = 0 := by_contra fun h => hx (pair_mem hq h)
    rw [hz,zero_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [evaluate_signed _ _ _ hν hU]
  exact smear_circulation D _ l hν hU i j y

theorem pairProbe_work (hν : IsFreeBoundaryState betaChi ν)
    (hU : Construction.Mesh.Local ν U r B)
    (hs : Supported D (samples ν a (fun _ : Fin 2 => Tail.truncate s p))) (hq : 0 < q)
    (hr : ∀ x ∈ nodes ν a s p q, Rigid a W x (thicken (box M)))
    (hv : ∀ x ∈ nodes ν a s p q, W.v x = curl (A x))
    (ha : ∀ x ∈ nodes ν a s p q, ∀ y ∉ box M, ∀ i j, A x i j y = 0)
    (l : Fin 2 → Fin 2) :
    2 * a.val * (∑ x ∈ nodes ν a s p q, pairWeight ν a s p q x *
      (velocity ν l x - Tail.gradient ν a U l W x)) =
      Probe.evaluate hU (pairProbe ν a D l s p q A M) := by
  let f (x : Fin 2 → Site) i j y := A x i j y * circulation ν U l x i j y
  calc
    _ = ∑ x ∈ nodes ν a s p q, pairWeight ν a s p q x *
        (∑ i, ∑ j, ∑ y ∈ box M, f x i j y) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [mul_left_comm,identity hν hU (hr x hx),hv x hx,pair_curl _ _ (ha x hx)]
      rfl
    _ = _ := by
      simp only [pairProbe,map_sum,← pairProbe_term hν hU hs hq,Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      exact Finset.sum_comm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward
end
