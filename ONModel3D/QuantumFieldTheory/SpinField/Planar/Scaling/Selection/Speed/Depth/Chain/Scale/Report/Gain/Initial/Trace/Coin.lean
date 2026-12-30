module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Sensor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Pack.Mask
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Separation

/-! The mixed report shows a complete pair at a revealed site. At every other site the missing fine symbol is replaced by a private draw. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace

open Finset StatisticalMechanics
open Recovery.Letter (Sensor Word)
open Carrier.Tier (coarse duo mix)
open Ladder (Level Matching Same through)
open UniqueCFT.Report (Law)
open scoped Classical

variable {A B : Type}

def kept (U : Set Site) (i : Site) (z : A × B) (a : A) :=
  if i ∈ U then z else (a,z.2)

variable [Fintype A] [Fintype B] (p : Law A) (U : Set Site)

def coin (i : Site) : Level (A × B) (A × B) where
  prob z y := ∑ a with kept U i z a = y, p.mass a
  nonneg _ _ := sum_nonneg fun _ _ => (p.positive _).le
  total z := (sum_fiberwise univ (kept U i z) p.mass).trans p.total
  reached y := by
    refine ⟨y,sum_pos (fun _ _ => p.positive _) ⟨y.1,mem_filter.mpr ⟨mem_univ _,?_⟩⟩⟩
    unfold kept
    split <;> rfl

theorem coin_in {i : Site} (hi : i ∈ U) (z y : A × B) :
    (coin p U i).prob z y = if z = y then 1 else 0 := by
  by_cases he : z = y <;> simp [coin,kept,hi,he,p.total]

theorem coin_out {i : Site} (hi : i ∉ U) (z y : A × B) :
    (coin p U i).prob z y = if z.2 = y.2 then p.mass y.1 else 0 := by
  by_cases he : z.2 = y.2 <;> simp [coin,kept,hi,Prod.ext_iff,he,sum_filter]

variable {L : ℕ} (P : Sensor A 0 L) (K : A → Law B)

theorem seen {i : Site} (hi : i ∈ U) (σ : SpinConfiguration 2) (y : A × B) :
    ((through (duo P K) (coin p U)).read σ i).mass y =
      (P.read σ i).mass y.1 * (K y.1).mass y.2 := by
  change (∑ z, ((duo P K).read σ i).mass z * (coin p U i).prob z y) = _
  simp [coin_in p U hi,mul_ite,duo]

theorem unseen {i : Site} (hi : i ∉ U) (σ : SpinConfiguration 2) (y : A × B) :
    ((through (duo P K) (coin p U)).read σ i).mass y =
      p.mass y.1 * ((coarse P K).read σ i).mass y.2 := by
  change (∑ z, ((duo P K).read σ i).mass z * (coin p U i).prob z y) =
      p.mass y.1 * ∑ a, (P.read σ i).mass a * (K a).mass y.2
  rw [Fintype.sum_prod_type,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  simp only [coin_out p U hi,mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true]
  exact mul_comm _ _

theorem same_coin [Nonempty A] [Nonempty B] :
    Same (through (duo P K) (coin p U)) (mix P (coarse P K) U) := by
  refine Ladder.same_mix P (coarse P K) (fun i hi => ?_) (fun i hi => ?_)
  · exact (Matching.private_draw _ K (seen p U P K hi)).symm
  refine (Matching.of_equiv (Equiv.refl _) ?_).trans
    (Matching.noise_left (fun σ => (coarse P K).read σ i) p).symm
  exact unseen p U P K hi

theorem coin_small [Nonempty A] [Nonempty B] [MeasurableSpace A] [MeasurableSingletonClass A]
    [MeasurableSpace B] [MeasurableSingletonClass B] {η : ℝ} (h : Carrier.Tier.Masks P (coarse P K) η) :
    Ladder.Everywhere (through (duo P K) (coin p U)) η :=
  (same_coin p U P K).symm.everywhere (h U)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace
end
