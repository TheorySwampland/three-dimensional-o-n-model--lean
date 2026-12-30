module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Mask
import Mathlib.Tactic.Positivity

/-! A finite sum of disclosed likelihood changes is preserved by lifting
to the original record. Its conditional drift is quadratic. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset UniqueCFT.Report
open scoped Classical

variable {X Y Z I H : Type} [Fintype X] [Fintype Y]
    {p q : Law X} {P Q : Law Y} {u : X → I} {v : X → H} {b : X → Z} {a : X → Y}
    {g f : X → ℝ} {n k : ℕ} {M d : ℝ}

theorem Image.weight_pull (h : Image p P a) (u : Y → I) (x : X) :
    weight p (u ∘ a) x = weight P u (a x) := by
  rw [weight_indicator,weight_indicator]
  exact h.mean (fun y => if u y = u (a x) then 1 else 0)

theorem Image.score_pull (h : Image p P a) (h' : Image q Q a) (u : Y → I) (x : X) :
    score p q (u ∘ a) x = score P Q u (a x) := by
  rw [score,score,h.weight_pull,h'.weight_pull]

def Factors (p q : Law X) (b : X → Z) (n : ℕ) (g : X → ℝ) : Prop :=
  ∃ F : Fin n → X → ℝ, (∀ i, ∃ (I H : Type) (u : X → I) (v : X → H), Sees u b ∧ Sees v b ∧
    ∀ x, F i x = score p q u x - score p q v x) ∧ ∀ x, g x = ∑ i, F i x

theorem Factors.one (hu : Sees u b) (hv : Sees v b)
    (he : ∀ x, g x = score p q u x - score p q v x) :
    Factors p q b 1 g :=
  ⟨fun _ => g,fun _ => ⟨_,_,_,_,hu,hv,he⟩,fun _ => by simp⟩

theorem Factors.cons (h : Factors p q b n f) (hu : Sees u b) (hv : Sees v b)
    (he : ∀ x, g x = (score p q u x - score p q v x) + f x) :
    Factors p q b (n+1) g := by
  obtain ⟨F,hF,hf⟩ := h
  let G := fun x => score p q u x - score p q v x
  refine ⟨Fin.cons G F,?_,fun x => ?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact ⟨_,_,_,_,hu,hv,fun _ => rfl⟩
    | succ i => simpa using hF i
  · simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,G,he,hf]

theorem Factors.pull {B : Y → Z} {F : Y → ℝ} (h : Factors P Q B n F)
    (ha : Image p P a) (ha' : Image q Q a) : Factors p q (B ∘ a) n (F ∘ a) := by
  obtain ⟨G,hG,hF⟩ := h
  refine ⟨fun i => G i ∘ a,fun i => ?_,fun x => hF (a x)⟩
  obtain ⟨_,_,u,v,hu,hv,he⟩ := hG i
  refine ⟨_,_,u ∘ a,v ∘ a,fun _ _ e => hu e,fun _ _ e => hv e,fun x => ?_⟩
  rw [ha.score_pull ha',ha.score_pull ha']
  exact he (a x)

theorem Factors.drift (h : Factors p q b n g) (hc : Close p q k M d) (hk : 0 < k) :
    Moment p k (n * (4 * charge M d)) (expect p b g) := by
  obtain ⟨F,hF,hg⟩ := h
  rw [funext hg]
  simpa only [card_univ,Fintype.card_fin] using hc.increments (y := b) hk univ F (fun i _ => hF i)

theorem Schedule.expectation (μ : Schedule) {V : Finset Site} {v : Site} (hv : v ∈ V)
    (p : Law X) (b : X → Z) (F : Finset Site → X → ℝ) (x : X) :
    expect p b (fun z => μ.mean V v (fun S => F S z)) x =
      μ.mean V v (fun S => expect p b (F S) x) := by
  simp only [μ.expand hv,expect,Law.mean,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm ..

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
