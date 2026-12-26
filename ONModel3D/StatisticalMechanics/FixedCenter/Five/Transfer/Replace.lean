module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Prism.Result
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Amplify.Raised

/-! The cost of raising exceptional radii is absorbed by the replacement trial. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Transfer

open MeasureTheory LeeYang PhaseDiagram Finset
open LayerBridge.Capacity (exchange)
open Moderate.Exchange (tableGain continuous_tableGain continuous_price)
open Split (Box avg law plus minus base)
open Closure (q p slack power)
open Exchange (Cost high floorRadius)
open Outer (Table)
open Transport (IsPlan)

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {u v : E → V} {J s : E → ℝ} {D t b h : ℝ} {l : ℕ} {A : Cost N D}
  {d w : V → ℝ} {π : Measure ((V → ℝ) × (V → ℝ))}

def extra (A : Cost N D) (t : ℝ) := A.loss t + q * A.one

theorem replace (hn : Network u v J D) (hd : Box d) (A : Cost N D)
    (s : E → ℝ) (l : ℕ) (t : ℝ) (B : Finset V) (hw : w ∈ Set.Icc 0 d) :
    high u v J s l (Amplify.raised B d w) ≤
      A.replacement u v J s l t w + extra A t * B.card := by
  let r := floorRadius N
  let y := Amplify.raised B d w
  let x := B.piecewise (fun _ => r) w
  have hy : y ∈ Set.Icc (0 : V → ℝ) 1 :=
    ⟨(Amplify.raised_mem B hw).1,(Amplify.raised_mem B hw).2.trans hd.small⟩
  have hr : 0 ≤ r := (Exchange.radius_pos N).le
  have hr' : r ≤ 1 := Exchange.radius_le N
  have hx : x ∈ Set.Icc (0 : V → ℝ) 1 := by
    have h := Moderate.Exchange.piecewise_mem hr hr' B (x := w)
      (fun i => ⟨hw.1 i,(hw.2 i).trans (hd.small i)⟩)
    exact ⟨fun i => (h i).1,fun i => (h i).2⟩
  have he (i : V) (hi : i ∉ B) : x i = y i := by
    rw [show y i = w i from Amplify.raised_of_notMem hi]
    exact Finset.piecewise_eq_of_notMem _ _ _ hi
  have hs := Amplify.change_sum_le (d := (1 : V → ℝ)) (B := B)
    ⟨fun _ => zero_lt_one,le_rfl⟩ hy hx he
  have hw' (i : V) : r * y i ≤ x i := by
    by_cases hi : i ∈ B
    · rw [show x i = r from Finset.piecewise_eq_of_mem _ _ _ hi]
      exact mul_le_of_le_one_right hr (hy.2 i)
    rw [he i hi]
    exact mul_le_of_le_one_left (hy.1 i) hr'
  let τ := fun e => 2^l * s e
  have h₁ := A.small hn y x (fun i => ⟨hy.1 i,hy.2 i⟩) (fun i => ⟨hx.1 i,hx.2 i⟩) hw' τ
  have h₂ : q * tableGain u v J (fun e => q * τ e) x - 0 * ∑ i, w i - A.loss t * B.card ≤
      A.replacement u v J s l t w := by
    unfold Cost.replacement Moderate.Exchange.price
    exact le_sup' (f := fun S : Finset V => q * tableGain u v J (fun e => q * τ e)
      (S.piecewise (fun _ => r) w) - 0 * ∑ i, w i - A.loss t * S.card) (mem_univ B)
  have hq := (zero_lt_one.trans Closure.q_gt).le
  change q * q * tableGain u v J τ y ≤ _ + (A.loss t + q * A.one) * _
  linarith only [h₂,mul_le_mul_of_nonneg_left h₁ hq,
    mul_le_mul_of_nonneg_left hs (mul_nonneg hq A.one_nonneg)]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Transfer
end
