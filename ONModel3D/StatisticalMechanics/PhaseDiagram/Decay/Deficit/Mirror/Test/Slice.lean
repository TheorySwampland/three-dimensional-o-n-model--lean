module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Test.Connect
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Rough.Budget

/-! The fixed-grid point estimate. Every gain of a retained sign is preserved through contraction and the sum over endpoint positions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Test

open Finset

open MeasureTheory
open Resample (Chart)
open Box (ends shifted)
open Mirror.Insert (Rule)
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)
open Table.Partition (Within)

variable {B f n g W R k K : ℕ} {A : Layout B f} {ε b : ℝ} {r : Fin n → Fin B}
  {D : Finset (Tag f n)} {ξ : Tag f n → Site} {z : Tag f n → Mark}
  {Λ α : Type} [Fintype Λ] [DecidableEq Λ] [DecidableEq α] {Q : Chart Λ α}
  {e : Λ ↪ Tag f n} {H : Finset (Endpoint f n)} {l d J : ℕ} {C Y X : ℝ}
  {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}

open Resample (pinned slice amount)

variable {V : Tag f n → Mark → ℝ} {s : ℝ}

def charge (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N))
    (R l W : ℕ) (C Y b s ε : ℝ) (m : ℕ) :=
  (Rough.cost b * (R/W:ℝ)^(3*s+6*ε)) * rate i j ν R l W C Y m

theorem charge_nonneg (i j : Fin N) (ν : ProbabilityMeasure (SpinConfiguration N))
    (R l W : ℕ) (C Y : ℝ) (hb : 0 ≤ b) (s ε : ℝ) (m : ℕ) :
    0 ≤ charge i j ν R l W C Y b s ε m :=
  mul_nonneg (mul_nonneg (zero_le_one.trans (Rough.cost_one hb)) (by positivity))
    (rate_nonneg _ _ _ _ _ _ _ _ _)

theorem product (hs : Rough.Scales g W R s) (h : A.Good g W R k K ε b) (he : 0 ≤ ε)
    (r : Fin n → Fin B) (D : Finset (Tag f n)) :
    ∏ a ∈ D, amount A K W b r a ≤ (Rough.cost b * (R/W:ℝ)^(3*s+6*ε))^#D := by
  rw [← prod_const]
  exact prod_le_prod₀ (fun a _ => Resample.amount_nonneg (zero_le_one.trans h.shift.one_le) _ _ _ _ _)
    fun a _ => hs.extra h he r a

theorem ordinary (hs : Rough.Scales g W R s) (h : A.Good g W R k K ε b) (he : 0 ≤ ε)
    (hI : Block.Input i j ν l W g C Y) (r : Fin n → Fin B) (hd : 2 * #D ≤ l)
    (ξ : Tag f n → Site) :
    |slice A i j ν R K W r D ξ| ≤ charge i j ν R l W C Y b s ε #D ^ #D := by
  have hb := zero_le_one.trans h.shift.one_le
  refine ((Resample.plain h hs.w_one r ξ D).collect hb
    (fun z => connected i j ν R A.p (A.w ∘ r) z D) (P := rate i j ν R l W C Y #D ^ #D)
    (fun _ _ _ hf _ => hf.connected_sum h hI hd)).trans ?_
  rw [charge, mul_pow]
  exact mul_le_mul_of_nonneg_right (product hs h he r D)
    (pow_nonneg (rate_nonneg _ _ _ _ _ _ _ _ _) _)

omit [DecidableEq α] in
theorem of_paid (hs : Rough.Scales g W R s) (h : A.Good g W R k K ε b)
    (he : 0 ≤ ε) (hx : 0 ≤ X)
    (hc : Q.Valid e D (pinned A K W r ξ) (A.coeff r) V)
    (hw : Resample.Residue A K W b r ξ D (Q.bases e (pinned A K W r ξ) D) V)
    (ht : ∀ u Z, Z ⊆ Q.bases e (pinned A K W r ξ) D → Box.Fiber A K W r D u Z →
      (∀ z ∈ Z, (∏ a ∈ D, V a (z a)) ≠ 0) → Paid A i j ν l W C Y r D Q e X Z) :
    |slice A i j ν R K W r D ξ| ≤ X * charge i j ν R l W C Y b s ε #D ^ #D := by
  have hb := zero_le_one.trans h.shift.one_le
  unfold Resample.slice
  rw [hc.sum]
  refine (hw.collect hb
    (fun z => run Q e z fun y => connected i j ν R A.p (A.w ∘ r) y D)
    (P := X * rate i j ν R l W C Y #D ^ #D)
    (fun _ _ hsub hf hv => connected_of_paid hx (ht _ _ hsub hf hv))).trans ?_
  rw [charge,mul_pow,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (product hs h he r D)
    (pow_nonneg (rate_nonneg _ _ _ _ _ _ _ _ _) _)) hx

theorem selected [Zero α] (hs : Rough.Scales g W R s) (h : A.Good g W R k K ε b)
    (he : 0 ≤ ε) (hr : IsReflectionPositiveState ν.toMeasure)
    (hI : Block.Input i j ν l W g C Y) (hS : Fee.Input i j ν l J W Y)
    (hj : Merge.Levels ((l:ℝ)^20) (W:ℝ) J)
    (hn : 1 ≤ l) (hd : 4 * #D ≤ d) (hd' : d ≤ l)
    (hh : Front H) (hx : 0 ≤ X)
    (hc : Q.Valid e D (pinned A K W r ξ) (A.coeff r) V)
    (hw : Resample.Residue A K W b r ξ D (Q.bases e (pinned A K W r ξ) D) V)
    (ht : ∀ z ∈ Q.bases e (pinned A K W r ξ) D, (∏ a ∈ D, V a (z a)) ≠ 0 →
      Nonempty (Offer A g W l d r D Q e H X z)) :
    |slice A i j ν R K W r D ξ| ≤ X * charge i j ν R l W C Y b s ε #D ^ #D :=
  of_paid hs h he hx hc hw fun _ _ hsub hf hv => term_sum hf hr hI hS hj hn hd hd' hh hx
    (fun z hz => ht z (hsub hz) (hv z hz))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Mirror.Test
end
