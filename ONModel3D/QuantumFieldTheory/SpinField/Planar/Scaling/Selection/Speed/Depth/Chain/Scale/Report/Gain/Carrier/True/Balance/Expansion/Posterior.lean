module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Expansion.Annulus
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Ring.Law

/-! All posterior coefficients can use the same clipped representative
and the same annuli. Restore its full layers after removing the exterior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset MeasureTheory Reference UniqueCFT.Report
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (combine group)
open Meet.Reading (Hilbert)
open Meet.Taylor (table logChange loss)
open Meet.Restart.Layer (translate)
open Feedback (summed)
open Real (exp)
open Critical.Cut (box_subset)
open scoped Classical

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {P : Precision} {p q : Letters A} {hp : ∀ S x, 0 < entries p S x}
    {hq : ∀ S x, 0 < entries q S x} {hh : Homogeneous q}
    {m s n a N I k i j : ℕ} {c d D b M κ : ℝ}
    {f g H : ∀ r, Word A r → ℝ}

open Meet.Taylor (logCost ratioCost)
open Meet.Reading (positive)
open Recovery.Layer.Band.Tree (le_combine)
variable {u l t r : ℕ} {e y : ℝ}

open Selection.Speed.Depth.Radial.Magnetic.Actual.Update
open Recovery.Layer.Band.Tree (extract)
open Tier (Route)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Taylor (kernel)

variable {U Z : Type} [Fintype U] {J : Word A m → Law U} {z : Word A m × U → Z}
    {v : Law (Word (Word A m × U) N)} {E W : Word (Word A m × U) N → ℝ}

theorem Annuli.posterior (h : Annuli P (Ring.record hq J N) z k s (t+1))
    (hs : 16 ≤ s) (hn : 7*Ring.radius s (t+1) ≤ n) (hN : Ring.cover (t+1) s ≤ N)
    (hw : Within P (combine N m)) (hk : 0 < k)
    (hW : ReadsOn (fun i : ↥(box N) => i.val ∈ box s) W)
    (hb : ∀ x, |W x| ≤ P.H^5)
    (hjet : JetClose P t j v (Ring.record hq J N))
    (hB : Boundary P (Ring.record hq J N) j n (logChange v (Ring.record hq J N))
      (energy (stub P H s) (combine N m) ∘ Fibre.fine))
    (hL : ∀ x, |logChange v (Ring.record hq J N) x| ≤ P.H)
    (hj : Fibre.order (t+1) k ≤ j) (hu : JetBudget P (t+1))
    (hh : Homogeneous q) (he : 0 < e) (hy : y ≤ P.H) (ht : exp (-(e*s)) ≤ P.E)
    (hH : Decays q ((P.reserve+1)*j) e y H) :
    Moment (Ring.record hq J N) k (P.err (Fibre.exponent (t+1)+26))
      (fun x => Balance.expect v (terminal z) W x -
        posteriorJet (Ring.record hq J N) (terminal z) (t+1)
          (energy H (combine N m) ∘ Fibre.fine) W x) := by
  have hb' (x) := (hb x).trans (P.pow_mono (by decide : 5 ≤ 6))
  have hL' (x) : |logChange v (Ring.record hq J N) x| ≤ P.H^6 :=
    (hL x).trans (by simpa only [pow_one] using! P.pow_mono (by decide : 1 ≤ 6))
  refine hjet.expand hk hj hu hb' fun i hi => ?_
  have h₁ := h.replace hs hn hN hw hk hW hb' hL' hB hj hu hi
  have h₂ := (order_mono k hi).trans hj
  have hr : s ≤ combine N m / 16 := by
    have := Ring.radius_le s (t+1)
    have := le_combine N m
    unfold Ring.cover at hN
    omega
  have h₃ := Ring.cut_panel hq J hh (Fibre.order_pos i hk) he hy
    (hH.mono (Nat.mul_le_mul_left _ h₂) le_rfl le_rfl) ht hr hw i
  have h₄ : Fibre.Cut P (Ring.record hq J N) (Fibre.order i k) W W :=
    ⟨hb,Moment.uniform _ _ (P.err_nonneg _) (fun _ => by
      rw [sub_self,abs_zero]; exact P.err_nonneg _)⟩
  exact (h₁.chain ((hu.degree i hi).cut hk (terminal z) h₃ h₄).reverse hk).relax (by omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
