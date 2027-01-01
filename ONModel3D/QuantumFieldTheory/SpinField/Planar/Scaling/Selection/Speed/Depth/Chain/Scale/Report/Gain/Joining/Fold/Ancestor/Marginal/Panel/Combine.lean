module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Panel.Tick
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Marginal.Node.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Triangle
import Mathlib.Tactic.Abel

/-! Cancel the common central observation and absorb the free scalar before summing the parent errors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Panel

open Finset Reference UniqueCFT.Report
open Recovery.Layer.Band.Tree (combine)
open Recovery.Letter (Word)
open Chain.Scale.Report.Gain (ReadsOn)
open Chain.Scale.Report.Gain.Carrier
open Chain.Scale.Report.Gain.Carrier.Balance
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Update (Layers)
open Meet.Taylor (table)
open Real (exp)
open scoped Classical

variable {A I : Type} {m N n s r d k : ℕ} {u : Site} {M D B c δ : ℝ}

open Meet.Reading (Hilbert positive)
open Tier (lo)
open Update.Ring (Step)
open Strip (includeTest halfway)
open StatisticalMechanics (move)
open PowerSeries (coeff logOf)

variable {ε : ℝ}

variable [Fintype A] {p : Law (Word A N)} {f g v w : Word A N → ℝ}

theorem triangle (hk : 0 < k) (hf : Discard p k M (f-g)) (hg : Discard p k B (g-v))
    (hw : Discard p k D (w-v)) : Discard p k (M+B+D) (f-w) := by
  obtain ⟨a,ha,h₁⟩ := hf
  obtain ⟨b,hb,h₂⟩ := hg
  obtain ⟨c,hc,h₃⟩ := hw
  refine ⟨a+b-c,fun x y h => ?_,?_⟩
  · simp only [Pi.add_apply,Pi.sub_apply,ha x y h,hb x y h,hc x y h]
  have h₄ := h₃.dom (g := fun x => -((w-v) x - c x)) (fun _ => (abs_neg _).le)
  refine (sharp_add hk (sharp_add hk h₁ h₂) h₄).dom fun x => le_of_eq (congrArg abs ?_)
  simp only [Pi.add_apply,Pi.sub_apply]
  abel

variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {z : Letters A} (hz : ∀ S x, 0 < entries z S x)

theorem centered (hh : Homogeneous z) (hs : 8*s ≤ N) (u : Site)
    {F G : Word A s → ℝ} {a : ℝ}
    (h : Moment (table z hz (box s)) k M (fun x => F x - G x - a)) :
    Discard (table z hz (box N)) k M (includeTest A s N u F - includeTest A s N u G) := by
  change Discard _ _ _ (halfway s u F - halfway s u G)
  by_cases hu : u ∈ box (N/2)
  · have h₀ := move_inside hu (by omega : N/2+s ≤ N)
    rw [Strip.halfway_eq hu h₀,Strip.halfway_eq hu h₀]
    exact ⟨fun _ => a,fun _ _ _ => rfl,((table_crop hz hh h₀).moment _).mpr h⟩
  rw [Strip.halfway_zero hu,Strip.halfway_zero hu,sub_zero]
  exact Discard.of_away (fun _ _ _ => rfl) h.nonneg

variable {q : Letters A} {K : Channel (width m) A} (hc : Meet.Mixing.Interior K)
    (hq : ∀ S x, 0 < entries q S x)

theorem assemble (hk : 0 < k) (hM : 0 ≤ M)
    {G : Layers A} {H : ℕ → Layers A}
    (h : ∀ u ∈ box N, Discard (table z hz (box N)) k M
      ((fun x => Node.tick G N x u) - Node.term hc hq H n N u)) :
    Discard (table z hz (box N)) k ((box N).card * M)
      (fun x => energy G N x - coeff (n+1) (logOf (Node.prediction hc hq H N x))) := by
  let a (u : ↥(box N)) : Word A N → ℝ := (fun x => Node.tick G N x u) - Node.term hc hq H n N u
  have he := Discard.sum univ (f := a) hk hM (fun i _ => h i.val i.property)
  rw [card_univ,Fintype.card_coe] at he
  refine Eq.mp (congrArg (Discard _ _ _) ?_) he
  funext x
  simp only [Finset.sum_apply,a,Pi.sub_apply,sum_sub_distrib,Node.predicted]
  refine congrArg (· - _) ?_
  rw [sum_coe_sort,Node.tick_sum]
  exact (sum_subset (Critical.Cut.box_subset (by omega : 3*N/4 ≤ N))
    (fun _ _ h => dite_eq_right h)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Marginal.Panel
end
