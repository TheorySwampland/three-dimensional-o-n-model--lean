module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Power.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Initial
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! At every degree, choose the dual input moment and the spatial
power once. The moment of the potential can subsequently be taken
as large as needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet

open Filter Finset Reference
open Meet.Green (discount discount_pos)
open Update.Power (Pair Bound)
open Chain.Scale.Report.Gain.Carrier.Tier (zero_decays)
open scoped Classical

abbrev Panel (A X : Type) (S : ℕ → ℕ) := ∀ s, X → ℕ → Pair A (S s)

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] {l : Filter ℕ} {R S : ℕ → ℕ}
    {p q : ℕ → ℕ → Letters A} {V W : Panel A X S}

def Tame (l : Filter ℕ) (R : ℕ → ℕ) (p q : ℕ → ℕ → Letters A) (V : Panel A X S) : Prop :=
  ∃ k a : ℕ, 2 ≤ k ∧ ∀ K : ℕ, 2 ≤ K → ∃ d > (0:ℝ), ∀ γ > (0:ℝ),
    ∃ C > (0:ℝ), ∀ᶠ s in l, ∀ x, ‖x‖ ≤ 1 → ∀ i < 2*R s,
      Update.Power.Bound (p s i) (q s i) K k a d (C*discount γ (i-R s)) (V s x i)

theorem Tame.zero : Tame (X := X) l R p q (fun s _ _ => (0 : Pair A (S s))) := by
  refine ⟨2,0,le_rfl,fun K hK => ⟨1,one_pos,fun γ _ =>
    ⟨1,one_pos,.of_forall fun s _ _ i _ => ?_⟩⟩⟩
  have h₀ := mul_nonneg zero_le_one (discount_pos γ ((i:ℤ)-R s)).le
  refine ⟨(zero_decays (p := p s i) (d := 1) (by omega : 1 ≤ K)).mono le_rfl le_rfl h₀,
    ⟨rfl,fun n _ f => ?_⟩⟩
  change |(0:ℝ)| ≤ _
  rw [abs_zero]
  exact mul_nonneg (mul_nonneg h₀ (by positivity)) (Reverse.normAt_nonneg _ _ _)

theorem Tame.add (h : Tame l R p q V) (g : Tame l R p q W) :
    Tame l R p q (fun s x j => V s x j + W s x j) := by
  obtain ⟨k,a,hk,h⟩ := h
  obtain ⟨j,b,_,g⟩ := g
  refine ⟨max k j,max a b,hk.trans (le_max_left _ _),fun K hK => ?_⟩
  obtain ⟨d,hd,h⟩ := h K hK
  obtain ⟨e,he,g⟩ := g K hK
  refine ⟨min d e,lt_min hd he,fun γ hγ => ?_⟩
  obtain ⟨C,hC,h⟩ := h γ hγ
  obtain ⟨B,hB,g⟩ := g γ hγ
  refine ⟨C+B,by positivity,?_⟩
  filter_upwards [h,g] with s hs gs x hx i hi
  rw [add_mul]
  exact ((hs x hx i hi).mono le_rfl (le_max_left _ _) (le_max_left _ _)
    (min_le_left _ _) le_rfl).add ((gs x hx i hi).mono le_rfl (le_max_right _ _)
      (le_max_right _ _) (min_le_right _ _) le_rfl) (by omega)

theorem Tame.scale (h : Tame l R p q V) (c : ℝ) :
    Tame l R p q (fun s x i => c • V s x i) := by
  obtain ⟨k,a,hk,h⟩ := h
  refine ⟨k,a,hk,fun K hK => ?_⟩
  obtain ⟨d,hd,h⟩ := h K hK
  refine ⟨d,hd,fun γ hγ => ?_⟩
  obtain ⟨C,hC,h⟩ := h γ hγ
  refine ⟨|c| * C+1,by positivity,?_⟩
  filter_upwards [h] with s hs x hx i hi
  refine ((hs x hx i hi).scale c).mono le_rfl le_rfl le_rfl le_rfl ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (discount_pos _ _).le

theorem Tame.sum {I : Type} {J : Finset I} {U : I → Panel A X S}
    (h : ∀ j ∈ J, Tame l R p q (U j)) :
    Tame l R p q (fun s x i => ∑ j ∈ J, U j s x i) := by
  induction J using Finset.induction_on with
  | empty => simpa only [sum_empty] using (Tame.zero (X := X) (S := S) (l := l)
      (R := R) (p := p) (q := q))
  | @insert i J hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun j hj => h _ (mem_insert_of_mem hj))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Jet
end
