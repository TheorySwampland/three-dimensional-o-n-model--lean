module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Wall.Channel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Wall.Mirror
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Wall

open Critical MeasureTheory Filter Stress.Fixed
open Uniqueness.Rank.Radial.Wall.Read (space)
open scoped Topology Ring

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {Q : FieldLaw 2} {Δ K C M : ℝ} {r : ℕ → ℕ}
    {κ : Type} [Fintype κ]
    {e : OrthonormalBasis κ ℝ (low Q Δ 21)}
    {G : ℕ → κ → Outer} {g : space Q Δ →L[ℝ] low Q Δ 21}

/-- A fixed finite family of exterior readings and one remote mirror are
tested against the *same* limiting vector. Only a subsequence is used. -/
def Relay (ν : ProbabilityMeasure (SpinConfiguration 2))
    (e : OrthonormalBasis κ ℝ (low Q Δ 21)) (r : ℕ → ℕ)
    (G : ℕ → κ → Outer) (g : space Q Δ →L[ℝ] low Q Δ 21) (K C : ℝ) : Prop :=
  ∀ (k : ℕ → ℕ), Tendsto k atTop atTop →
    ∀ (X : ∀ i, Test (r (k i))) (M : ℝ), 0 ≤ M →
      (∀ᶠ i in atTop, prediction (X i).val (r (k i)) ≤ M) →
    ∀ (h : ℕ → ℕ) (u : ℝ), K < u →
      Tendsto (fun i => (h i : ℝ) / r (k i)) atTop (𝓝 u) →
    ∃ (l : ℕ → ℕ) (w : space Q Δ), Tendsto l atTop atTop ∧ ‖w‖ ≤ C*M ∧
      Tendsto (fun i => row e ν (r (k (l i))) (G (k (l i))) (X (l i))) atTop (𝓝 (g w)) ∧
      ∀ ε > (0 : ℝ), ∀ᶠ i in atTop,
        Shell.mirror ν (X (l i)).val (h (l i)) ≤ ‖step Q Δ (K/u) w‖ + ε

/-- The constant here depends on the norm of the limiting exterior
row, so it stays bounded as the row approximation improves. -/
theorem Relay.bounded (h : Relay ν e r G g K C) (hr : Tendsto r atTop atTop)
    (hg : ‖g‖ ≤ 2) :
    ∀ᶠ i in atTop, ∀ X : Test (r i), prediction X.val (r i) ≤ 1 →
      ‖row e ν (r i) (G i) X‖ ≤ 2*C+1 := by
  by_contra hn
  obtain ⟨k,hk,hbad⟩ := exists_seq_forall_of_frequently (not_eventually.mp hn)
  push Not at hbad
  choose X hx hy using hbad
  obtain ⟨J,hJ⟩ := exists_nat_gt K
  have ht : Tendsto (fun i => ((J*r (k i) : ℕ):ℝ) / r (k i)) atTop (𝓝 (J:ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(hr.comp hk).eventually_gt_atTop 0] with i hi
    have hi' : 0 < (r (k i):ℝ) := Nat.cast_pos.mpr hi
    rw [Nat.cast_mul,mul_div_cancel_right₀ _ hi'.ne']
  obtain ⟨l,w,_,hw,he,_⟩ := h k hk X 1 zero_le_one (.of_forall hx) _ _ hJ ht
  rw [mul_one] at hw
  have hl := g.le_of_opNorm_le_of_le hg hw
  obtain ⟨i,hi⟩ := (he.norm.eventually_lt_const (hl.trans_lt (lt_add_one _))).exists
  exact (hy (l i)).not_ge hi.le

theorem Relay.reflected (h : Relay ν e r G g K C) (hM : 0 ≤ M)
    {X : ∀ i, Test (r i)}
    (hx : ∀ᶠ i in atTop, prediction (X i).val (r i) ≤ M)
    (hz : ∀ᶠ i in atTop, row e ν (r i) (G i) (X i) = 0) :
    Reflected ν g r (fun i => (X i).val) K (C*M) := by
  intro k j hk u hu ht
  obtain ⟨l,w,hl,hw,he,hm⟩ := h k hk (fun i => X (k i)) M hM (hk.eventually hx) j u hu ht
  have hv : g w = 0 := tendsto_nhds_unique_of_eventuallyEq he tendsto_const_nhds
    ((hk.comp hl).eventually hz)
  exact ⟨w,hw,hv,fun ε hε => hl.frequently (hm ε hε).frequently⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Wall
end
