module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Sweep
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local.Base
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Site.Square

/-! Sums over all paths with one, two or three marks in continuous windows. A path whose second mark lies in the site window is a pair of arms at its first mark. In all large boxes the sums converge to the integrals of the readings in the scaling limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local

open MeasureTheory Filter Set QFTInfra.Foundation Threshold
open _root_.QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Lattice
open Harmonic.Spatial (point)
open Site (weigh walk weigh_swap run_perm run_flip)
open scoped Topology
variable {P ι : Type} {U : Ultrafilter ι} {v : ι → ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)} {η t r δ : ℝ}
  {π φ χ : Point 2 → ℝ} {a : P → Point 2 → ℝ} {ψ : ℕ → Point 2 → ℝ} {Λ : ι → Finset Site}

section Definition
variable (Λ : Finset Site) (ν : ProbabilityMeasure (SpinConfiguration 2)) (n : ℕ) (π a φ χ b : Point 2 → ℝ)

/-- Paths from a to b with a mark in π. -/
def plainSum : ℝ := weigh (inside Λ (mark ν n π)) fun x => weigh (inside Λ (leg ν n a)) fun c =>
  weigh (inside Λ (leg ν n b)) fun c' => walk (freeGraph betaChi_pos.le Λ) [(x,c),(x,c')]

/-- Paths from a to b with a mark in π and then a mark in φ. -/
def crossSum : ℝ := weigh (inside Λ (mark ν n π)) fun x => weigh (inside Λ (leg ν n a)) fun c =>
  weigh (inside Λ (mark ν n φ)) fun y => weigh (inside Λ (leg ν n b)) fun c' =>
    walk (freeGraph betaChi_pos.le Λ) [(x,c),(x,y),(y,c')]

/-- Paths from a to b with a mark in φ, then a mark in π, and then a mark in χ. -/
def armsSum : ℝ := weigh (inside Λ (mark ν n π)) fun x => weigh (inside Λ (mark ν n φ)) fun y =>
  weigh (inside Λ (leg ν n a)) fun c => weigh (inside Λ (mark ν n χ)) fun y' => weigh (inside Λ (leg ν n b)) fun c' =>
    walk (freeGraph betaChi_pos.le Λ) [(x,y),(y,c),(x,y'),(y',c')]

/-- Paths from a to b with a mark in π, then a mark in φ, and then a mark in χ. -/
def tailSum : ℝ := weigh (inside Λ (mark ν n π)) fun x => weigh (inside Λ (leg ν n a)) fun c =>
  weigh (inside Λ (mark ν n φ)) fun y => weigh (inside Λ (mark ν n χ)) fun y' => weigh (inside Λ (leg ν n b)) fun c' =>
    walk (freeGraph betaChi_pos.le Λ) [(x,c),(x,y),(y,y'),(y',c')]

theorem tail_eq : tailSum Λ ν n π a φ χ b = armsSum Λ ν n φ a π χ b := by
  rw [tailSum,armsSum]
  refine Eq.trans (congrArg (weigh _) (funext fun x => weigh_swap _ _ _)) ((weigh_swap _ _ _).trans ?_)
  refine congrArg (weigh _) (funext fun y => congrArg (weigh _) (funext fun x => congrArg (weigh _) (funext fun c => congrArg (weigh _) (funext fun y' =>
    congrArg (weigh _) (funext fun c' => ?_)))))
  have h : walk (freeGraph betaChi_pos.le Λ) [(x,c),(x,y),(y,y'),(y',c')] =
      walk (freeGraph betaChi_pos.le Λ) [(x,y),(x,c),(y,y'),(y',c')] :=
    congrArg (Site.nu _) (run_perm _ (List.Perm.swap ..))
  rw [h]
  exact congrArg (Site.nu _) (run_flip _ x y _)
end Definition

/-- The unit of a sum over the site window. -/
theorem Hall.weigh_site (H : Hall ν U v r δ π a ψ Λ) (i : H.S) (F : ↥(Λ i) → ℝ) :
    weigh (inside (Λ i) (mark ν (v i) π)) F =
      (∑ x : ↥(Λ i), π (point (v i) x.val)*((H.stage i).double x*F x))/((2:ℝ)^(v i))^3 := by
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  change π (point (v i) x.val)/markUnit ν (v i)*F x = π (point (v i) x.val)*((Qualification.amplitude ν (2^(v i)))⁻¹*F x)/_
  rw [markUnit]
  have h₁ := (Qualification.amplitude_pos H.free (2^(v i))).ne'
  field_simp

/-- The square of a centred time, summed over all sites. -/
theorem Hall.square (H : Hall ν U v r δ π a ψ Λ) (hπ : 0 ≤ π) (i : H.S) (p : P) (k : ℕ) (c : ℝ) :
    0 ≤ c^2*plainSum (Λ i) ν (v i) π (a p) (a p)-4*c*crossSum (Λ i) ν (v i) π (a p) (ψ k) (a p) +
      2*armsSum (Λ i) ν (v i) π (a p) (ψ k) (ψ k) (a p)+4*tailSum (Λ i) ν (v i) π (a p) (ψ k) (ψ k) (a p) := by
  have h := Finset.sum_nonneg fun x (_ : x ∈ (Finset.univ : Finset ↥(Λ i))) => mul_nonneg (hπ (point (v i) x.val))
    ((H.stage i).second_positive (x := x) ((H.stage i).leg_nonneg p) ((H.stage i).mark_nonneg k) c)
  have h' := div_nonneg h (show (0:ℝ) ≤ ((2:ℝ)^(v i))^3 by positivity)
  rw [plainSum,crossSum,armsSum,tailSum,H.weigh_site,H.weigh_site,H.weigh_site,H.weigh_site]
  refine h'.trans_eq ?_
  simp only [mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,add_div,sub_div]
  have e (d : ℝ) (f : ↥(Λ i) → ℝ) : (∑ x : ↥(Λ i), π (point (v i) x.val)*(d*f x))/((2:ℝ)^(v i))^3 =
      d*((∑ x : ↥(Λ i), π (point (v i) x.val)*f x)/((2:ℝ)^(v i))^3) := by
    rw [mul_div_assoc',Finset.mul_sum]
    exact congrArg (·/_) (Finset.sum_congr rfl fun x _ => mul_left_comm ..)
  rw [e,e,e,e]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local
end
