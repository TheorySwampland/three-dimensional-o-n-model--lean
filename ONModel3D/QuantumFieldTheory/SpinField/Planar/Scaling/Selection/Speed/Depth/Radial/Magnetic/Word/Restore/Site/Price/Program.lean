module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Price.Length
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Raw comparison uses only the actual mass. The enlarged stationary second moment is kept separate for the final Taylor comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData.Price

open Filter Asymptotics Finset PowerSeries Real WordJet
open Meet (PositiveScale window depth)
open Meet.Graph (Slot Growth Control Transfer magnetic)
open scoped Classical Topology

variable {ι : Type} {l : Filter ι} {a z g : ι → ℝ} {t : ι → Table}
    {B K L c H γ : ℝ} {D : ℕ}

structure Program (l : Filter ι) (a : ι → ℝ) (D : ℕ) (t : ι → Table)
    (z : ι → ℝ) (L B K c H : ℝ) : Prop where
  one : 1 ≤ B
  localCost : 0 ≤ K
  globalCost : 0 ≤ H
  length : ∀ᶠ i in l, ((t i).legs.card:ℝ) ≤ L * window a i
  actual : ∀ᶠ i in l, (t i).actual.Second (2*B)
  stationary : ∀ᶠ i in l, Paid (t i) (z i) (depth a D i) B K c (H*window a i)
  moment : ∀ m d : ℕ, ∀ᶠ i in l, (t i).moment m (√(a i))⁻¹ d * a i ≤ 1
  variation : ∀ A : ℕ, ∀ᶠ m in atTop, (fun i => (t i).variation m) =O[l] fun i => a i ^ A

theorem program (ha : PositiveScale l a) (hB : 1 ≤ B) (hK : 0 ≤ K) (hH : 0 ≤ H)
    (hl : ∀ᶠ i in l, ((t i).legs.card:ℝ) ≤ L * window a i)
    (hq : ∀ᶠ i in l, (t i).actual.Second (2*B))
    (hp : ∀ᶠ i in l, Paid (t i) (z i) (depth a D i) B K c (H*window a i))
    (hi : ∀ j d : ℕ, ∀ᶠ i in l, (t i).Individual (√(a i))⁻¹ j d (√(a i))⁻¹)
    (hγ : 0 ≤ γ) (hg : ∀ᶠ i in l, 0 ≤ g i ∧ 1 + g i ≤ exp (γ * depth a D i))
    (he : ∀ A : ℕ, ∀ᶠ m in atTop, ∀ᶠ i in l, (t i).Raw m (g i) (a i ^ A)) :
    Program l a D t z L B K c H := by
  refine ⟨hB,hK,hH,hl,hq,hp,individual_moment ha hl hi,?_⟩
  intro A
  obtain ⟨b,hb⟩ := mark_cost ha hγ (hg.mono fun _ h => h.2)
  have hu : ∀ᶠ i in l, ((t i).legs.card + 1 : ℝ) * a i ≤ 1 := by
    filter_upwards [log_cost ha hl zero_le_one 1,ha.pos,ha.zero.eventually_le_const zero_lt_one]
      with i h h₀ h₁
    rw [mul_one,pow_one] at h
    have hs := sqrt_pos.mpr h₀
    have ht : √(a i) ≤ 1 := by simpa using sqrt_le_sqrt h₁
    refine (mul_le_mul_of_nonneg_right h h₀.le).trans ?_
    rw [inv_mul_le_iff₀ hs,mul_one]
    exact (sq_sqrt h₀.le).symm.le.trans (pow_le_of_le_one hs.le ht (by decide : (2:ℕ) ≠ 0))
  filter_upwards [he (A+b+1)] with m hm
  apply IsBigO.of_norm_eventuallyLE
  filter_upwards [hm,hg,hu,hb,ha.pos,hq] with i hv hf hn hk hi₀ hq'
  have hm₀ : ∑ x ∈ (t i).atoms, (t i).q x ≤ 1 := hq'.actual.mass
  have hpos : 0 ≤ (t i).variation m := sum_nonneg ((t i).cost_nonneg m)
  rw [Real.norm_of_nonneg hpos]
  refine (hv.variation hf.1 hm₀).trans ?_
  have hmul := mul_le_mul hn hk (mul_nonneg (add_nonneg zero_le_one hf.1)
    (pow_nonneg hi₀.le _)) zero_le_one
  calc
    _ = (((t i).legs.card + 1 : ℝ) * a i) * ((1+g i) * a i^b) * a i^A := by
      rw [pow_succ,pow_add]
      ring
    _ ≤ _ := mul_le_of_le_one_left (pow_nonneg hi₀.le _) (hmul.trans_eq (one_mul _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.SiteData.Price
end
