module

public import ONModel3D.StatisticalMechanics.Cylinder.Posterior.Enumeration
public import ONModel3D.StatisticalMechanics.Cylinder.Posterior.Integrated
public import ONModel3D.StatisticalMechanics.Cylinder.Posterior.Estimate
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell

/-! Apply the spin-coordinate flow estimate to each actual image of a
union of boxes. Injectivity is needed for the lower bound on the number
of sampled sites as well as the count of weak amplitudes. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Posterior

open MeasureTheory PhaseDiagram Stiffness.Mark
open Scalar (cells badRate)
open Real (exp)
open Direction (north)
open High (Torus)
open scoped InnerProductSpace

variable {N L a b d : ℕ+} {β m h W : ℝ} {v : Spin N}
  {P R k : ℕ} {A : Finset (Finset Site)} {C S : Finset Site}

theorem Plan.subfamily (Q : Plan m (W * N.val)) (hm : 0 < m)
    (hu : projected v m ∈ Set.Icc (0:ℝ) 1) (hv : m/2 ≤ projected v m)
    (hb : Spread.Bounds N β P W) (hs : Selected.Size P L a b d)
    (hf : Family Q.r R k A) (hR : 3*R ≤ L.val)
    (hi : Set.InjOn (High.box a b d) (box (3*R) : Set Site))
    (x : Torus a b d) (h : ℝ) (hC : C ∈ A) (hS : S ⊆ C) (hk : k ≤ 4*S.card) :
    (∫ σ, price β (High.box a b d) (amplitude v σ)
      (along v.val (fun _ => h • (north N).val))
      ((cells Q.r S).image (place x (High.box a b d))) (projected v m) Q.t
        ∂Ghost.law N β (High.box a b d) h) ≤
      2 * (exp (-badRate * k) + exp (Q.cost * k) *
        loss (Ghost.law N β (High.box a b d) h) m Q.δ) := by
  let U := cells Q.r S
  let p := High.box a b d
  let Z := U.image (place x p)
  let μ := Ghost.law N β p h
  have hU : U ⊆ box (3*R) := (Scalar.cells_mono _ hS).trans (hf.inside C hC)
  have hI : Set.InjOn p (U : Set Site) := hi.mono (Finset.coe_subset.mpr hU)
  have hZ : Z.card = U.card :=
    Finset.card_image_of_injOn fun _ ha _ hb he => hI ha hb (add_left_cancel he)
  have hG (c : Fin N) (t : ℝ) :
      (∫ σ, exp (t * ((∑ i ∈ Z, (σ i).val c) - Z.card * torusMean σ c)) ∂μ) ≤
        exp ((W * (Q.r:ℝ)^2 * Z.card) * t^2) := by
    refine (hb hs (hU.trans (QuantumFieldTheory.SpinField.Critical.Cut.box_subset hR))
      hI ((hf.good C hC).2.2 S hS) x h c t).trans_eq ?_
    exact congrArg exp (by change W * t^2 * (Q.r:ℝ)^2 * Z.card = _; ring)
  obtain ⟨hl,hr⟩ := hf.quarter hC hS hk
  refine Q.price_le hm hu hv (hl.trans_eq hZ.symm) (hZ.trans_le hr) fun t => ?_
  refine (axis v hG t).trans_eq ?_
  exact congrArg exp (by change _ = W * N.val * (Q.r:ℝ)^2 * Z.card * t^2; ring)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Posterior
