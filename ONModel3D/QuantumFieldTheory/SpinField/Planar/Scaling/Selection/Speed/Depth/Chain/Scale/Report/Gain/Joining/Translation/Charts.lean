module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Vacuum.Trial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Compare

/-! Derive the sparse analytic bounds and the finite-trial rate from local matched histories and the unmarked vacuum reduction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Attach

open Finset Filter Shield.Frontier.Letter
open Real (exp log)
open Joining.Precision.Partition (next count_next added_next free free_disjoint)
open scoped Classical Topology

open Reflect.Readout (Reads)
open Metric

variable {A : Type} [MeasurableSpace A] [Fintype A] [Nonempty A] [MeasurableSingletonClass A]
    {T : ℕ → Tilt A} {s δ K : ℝ}

def Charts (T : ℕ → Tilt A) (s : ℝ) : Prop :=
  ∀ p k : ℕ, ∃ (B c : ℝ) (D d h : ℕ), 1 ≤ B ∧ 0 < c ∧ c ≤ log 2/4 ∧ ∀ᶠ m in atTop,
    ∀ n : ℕ, 8*n ≤ m → ∀ l ≥ m,
    ∀ {V : Finset Site}, V ⊆ window n → V.card ≤ p →
    ∀ a : ℕ, (∃ u, V ⊆ StatisticalMechanics.move u (window a)) →
    ∀ {f : Test A}, Reads V f → ∃ (x : Launch (T m) f s B c m a)
      (z : Launch (T l) f s B c m a), x.Paired z p k D d h

theorem Charts.ledger (h : Charts T s) (hs : 0 < s) : Ledger T s := by
  intro p k
  obtain ⟨B,c,D,d,h,hB,hc,hc',he⟩ := h p k
  obtain ⟨H,hh⟩ := initial_count D p k
  refine ⟨B,c,d+1,H+h,hB,hc,?_⟩
  filter_upwards [he] with m hm n hn l hl V hv hp a ha f hf
  obtain ⟨x,z,hx⟩ := hm n hn l hl hv hp a ha hf
  exact ⟨_,_,x.cut hc',z.cut hc',fun _ hr => hx.early hs (zero_le_one.trans hB) hh hr⟩

open Vacuum (Reduction single initial average trial_nonzero)

theorem Charts.estimates (h : Charts T s) (hs : 0 < s)
    (hd : s ≤ δ) (ht : ∀ m, (T m).Disk δ K)
    (hr : ∀ m, ∀ z ∈ ball (0:ℂ) s,
      Reduction single (T m).zone (Vacuum.initial (T m) z) (average (T m))) :
    Tube T s ∧ CauchyRate T := by
  have hl := h.ledger hs
  have hb := hl.tube ht hs hd fun m z hz => trial_nonzero _ _ (hr m z hz)
  exact ⟨hb,hl.rate hb⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Attach
end
