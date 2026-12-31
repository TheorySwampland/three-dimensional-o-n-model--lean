module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Observed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Cancel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Quadratic.Update

/-! Compare the two finite updates. Conditional exchange cancels
the first variation against the terminal log mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset UniqueCFT.Report Reference StatisticalMechanics NonGaussian
open Recovery.Letter (Word)
open Tier (Route)
open Meet.Taylor (table logChange)
open Meet.Reading (Hilbert)
open Real (exp)
open Critical.Cut (box_subset)
open scoped Classical

variable {U A : Type} [Fintype U] [Fintype A]
    [MeasurableSpace U] [MeasurableSingletonClass U] [Nonempty U]
    [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {P : Precision} {s N k m : ℕ} {p q : Marginals (Word A m)} {J : Word A m → Law U}
    {b : U → A} {G : Book (Word A m) U} {μ : Schedule} {r : Route A (Word A m)}
    {q' : Letters A} {hq' : ∀ S x, 0 < entries q' S x}
    {B a d D c C : ℝ} {f g : Word (Word A m) s → ℝ}

theorem ScreenBudget.response (h : ScreenBudget P μ r J b G p q k s N)
    (hr : (r.length:ℝ) ≤ P.H) (hc : Close (p N) (q N) k B a)
    (hB : B ≤ P.H) (ha : a^2 ≤ P.err 2)
    (hf : ∀ x, |f x| ≤ P.H^7) :
    Moment (tape (q N) J) k (P.err 80) (fun x =>
      (updateWord μ r (p N) (placed f N 0) - updateWord μ r (q N) (placed f N 0)) (lastWord b x) -
      cov (tape (q N) J) (lastWord b) (placed (combined G μ (p s) 0 f) N 0)
        (fun z => logChange (p N) (q N) (Prod.fst ∘ z)) x) := by
  have hz (j) : (0:Site) ∈ box j := Critical.mem_box_norm.mpr (by simp)
  let F := combined G μ (p N) 0 (placed f N 0)
  let F' := placed (combined G μ (p s) 0 f) N 0
  let L := fun z : Word (Word A m × U) N => logChange (p N) (q N) (Prod.fst ∘ z)
  have hb (x) : |F x| ≤ P.H^16 := by
    exact (P.abs_add (placed_bound (P.pow_pos _).le hf N 0 (Prod.fst ∘ x))
      (h.change_bound le_rfl (hz N) x)).trans (P.pow_mono (by decide))
  have he := (h.track.response μ (hz N) hc h.pos (P.pow_pos _).le hb).mono
    (Precision.response_bound hr hc.nonneg hB ha)
  have hL (x) : |L x| ≤ P.H^1 := by
    rw [pow_one]
    exact (hc.uniform _).trans hB
  have hi : StatisticalMechanics.move 0 (box s) ⊆ box N := by
    rw [Tier.move_zero]
    exact box_subset (by have := h.size; omega)
  have hd : Moment (tape (q N) J) k (P.err 6) (fun x => F x - F' x) := by
    refine (h.near (hz _)).dom fun x => le_of_eq (congrArg abs ?_)
    simp only [F,F',combined,placed,dite_eq_left hi]
    exact add_sub_add_left_eq_sub _ _ _
  have hu := hd.against (lastWord b) h.pos hL
  rw [cov_comm,cov_sub,cov_comm _ _ L F,cov_comm _ _ L F'] at hu
  exact (he.chain hu h.pos).relax (by decide)

theorem ScreenBudget.exchange (h : ScreenBudget P μ r J b G p q k s N)
    (hh : Homogeneous q')
    (hpair : Pairing P (fun n => tape (q n) J) (b ∘ Prod.snd) hq' k s N)
    (hr : (r.length:ℝ) ≤ P.H) (hc : Close (p N) (q N) k B a)
    (hB : B ≤ P.H) (ha : a^2 ≤ P.err 2) (hd : 0 < d)
    (hf : Bulk P (q N) k (16*s) (3*s) 7 27 (logMass (p N)) f)
    (hg : Bulk P (q N) k (16*s) (3*s) 8 28 (logChange (p N) (q N)) g) :
    ApproxShifts hh hq' k d (pathCost d N (P.H^33)) (P.err 85)
      ((Hilbert.tests q').expand (box N)
        (updateWord μ r (p N) (placed f N 0) - updateWord μ r (q N) (placed f N 0))) := by
  have hw := h.within.lower (by have := hpair.size; omega : 16*s ≤ N)
  refine hpair.cancel hh (h.observed hw hf)
    (((hg.shrink hw).tape J).relax (by decide) (by decide)) ?_ hd
    (h.response hr hc hB ha hf.cell)
  exact fun _ _ he => congrArg (logMass ((p N).bind (batch r.kernel))) he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
