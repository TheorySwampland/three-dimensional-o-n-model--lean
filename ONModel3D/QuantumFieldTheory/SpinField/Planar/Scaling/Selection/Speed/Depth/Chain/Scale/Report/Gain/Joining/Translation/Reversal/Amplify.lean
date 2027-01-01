module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Close
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! Charge every selected object, even in the first layer. With no retained objects only the unmarked reference term remains. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal


open Finset Filter Shield.Frontier.Letter
open Real (exp log)
open Attach (Layers sumRate)
open Joining.Precision.Partition (next count_next added_next)
open scoped Classical Topology

variable {I X : Type} {S V : Finset I} {G : Mesh X} {U Y : I → Finset X}
    {w : I → ℂ} {f g : Finset I → ℂ} {d : I → ℕ} {n L j k : ℕ}
    {B y u : ℝ} {R : Register X} {x z : ℂ}

theorem erased (G : Mesh X) (S : Finset I) (U : I → Finset X) (M : Finset X)
    (w : I → ℂ) (g : Finset I → ℂ) :
    g ∅ = ∑ V ∈ S.powerset with Attached (G.neighbors S U) (G.hits S U M) V,
      (∏ i ∈ V, w i) * saved ∅ V (g V) := by
  have h : Attached (G.neighbors S U) (G.hits S U M) ∅ :=
    fun _ hs hne => (hne.ne_empty (subset_empty.mp hs)).elim
  rw [sum_eq_single_of_mem ∅ (mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),h⟩)]
  · simp [saved]
  intro V _ hv
  rw [saved,ite_eq_right (fun hc => hv (subset_empty.mp hc)),mul_zero]

theorem paid_step (hj : j < n) (hc : G.Capacity L)
    (hu : 0 ≤ u) (hy : 1 ≤ y)
    (ht : sumRate L (y*u) j n ≤ 1) (hk : R.count n j ≤ k)
    (hm : ∀ i ∈ S, (U i).card ≤ d i) (ha : ∀ i ∈ S, (Y i).card ≤ d i)
    (hb : ∀ a, ∑ i ∈ S with a ∈ U i, ‖w i‖ * exp (2*(d i:ℝ)) ≤ u*(1/4)^j)
    (hx : x = ∑ V ∈ S.powerset with Attached (G.neighbors S U) (G.hits S U (R.current j)) V,
      (∏ i ∈ V, w i) * f V)
    (more : ∀ V ⊆ S, Attached (G.neighbors S U) (G.hits S U (R.current j)) V →
      ∀ a, sumRate L (y*u) (j+1) n ≤ 1 →
      (Joining.Precision.Partition.next R j (V.biUnion Y)).count n (j+1) ≤ a →
      Paid B y a (sumRate L (y*u) (j+1) n) (f V) (g V)) :
    Paid B y k (sumRate L (y*u) j n) x (g ∅) := by
  have he : sumRate L (y*u) j n = L*(y*u*(1/2)^j) + sumRate L (y*u) (j+1) n :=
    sum_eq_sum_Ico_succ_bot hj _
  rw [he] at ht ⊢
  have hy₀ := zero_le_one.trans hy
  have hr : 0 ≤ (L:ℝ)*(y*u*(1/2)^j) := by positivity
  have ht' := (le_add_of_nonneg_left hr).trans ht
  have hl : (L:ℝ)*(y*u*(1/2)^j) ≤ 1 :=
    (le_add_of_nonneg_right (sum_nonneg fun _ _ => by positivity)).trans ht
  have hstamp (a : X) : ∑ i ∈ S with a ∈ U i, stamp ∅ y w i * exp (2*(d i:ℝ)) ≤ y*u*(1/2)^j := by
    rw [mul_assoc]
    simp only [stamp,notMem_empty,ite_false,mul_assoc,← mul_sum]
    exact mul_le_mul_of_nonneg_left ((hb a).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) (by norm_num) _) hu)) hy₀
  have hz := G.anchored R hj hc (by positivity : 0 ≤ y*u*(1/2)^j) hl hm hstamp
  have hz' : Anchored S (G.hits S U (R.current j)) (G.neighbors S U)
      (stamp ∅ y w) d (y*u*(1/2)^j) (L*(y*u*(1/2)^j)*k) :=
    { hz with initial := hz.initial.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hk) hr) }
  refine .next (g := g) hz' ht' hx (erased _ _ _ _ _ _) ?_
  intro V hV hA
  have hv := mem_powerset.mp hV
  refine more V hv hA _ ht' ?_
  refine ((Joining.Precision.Partition.next R j (V.biUnion Y)).next n j hj).trans
    (Nat.add_le_add ?_ (added_next R j ha V hv))
  rwa [count_next]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal
end
