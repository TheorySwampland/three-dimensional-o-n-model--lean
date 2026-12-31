module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Separate
import Mathlib.Tactic.FieldSimp

/-! A separation bound with a possibly different deterministic report at each site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset MeasureTheory StatisticalMechanics NonGaussian
open Recovery.Layer.Band (domain)
open Recovery.Letter (Sensor Word)
open Meet.Reading (project)
open UniqueCFT.Report (Law)
open Ladder (Level Table)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {X A : Type} [Fintype X] {m n N L : ℕ} {b : Site → X → A}
    {D : Sensor X 0 L} {ν : ProbabilityMeasure Ω}

def chart (b : Site → X → A) (x : Word X N) : Word A N := fun i => b i.val (x i)

def localChart (b : Site → X → A) (h : box n ⊆ box N) (x : Word X N) :=
  project h (chart b x)

def Edge (b : Site → X → A) (n : ℕ) (H : Word X N → ℝ) : Prop :=
  ∀ x y, chart b x = chart b y →
    (∀ i : ↥(box N), i.val ∉ domain n → x i = y i) → H x = H y

def Barrier (p : Law (Word X N)) (b : Site → X → A) (m : ℕ) (h : box n ⊆ box N) (ε : ℝ) : Prop :=
  ∀ F : Word X N → ℝ, (∀ x, |F x| ≤ 1) →
    ReadsOn (fun i : ↥(box N) => i.val ∈ box m) F →
    ∃ g : Word X N → ℝ, Sees (localChart b h) g ∧
      ∀ H : Word X N → ℝ, (∀ x, |H x| ≤ 1) → Edge b n H →
        |p.mean (fun x => (F x - g x) * H x)| ≤ ε

variable {p : Law (Word X N)} {h : box n ⊆ box N} {ε M : ℝ} {F : Word X N → ℝ}

theorem Shield.barrier {a : X → A} (hs : Shield p a m h ε) :
    Barrier p (fun _ => a) m h ε := by
  intro F hf hF
  obtain ⟨g,hg⟩ := hs F hf hF
  exact ⟨fun x => g (innerOutput a h x),fun _ _ e => congrArg g e,hg⟩

theorem Barrier.scale (hs : Barrier p b m h ε) (hM : 0 < M) (hf : ∀ x, |F x| ≤ M)
    (hF : ReadsOn (fun i : ↥(box N) => i.val ∈ box m) F) :
    ∃ g : Word X N → ℝ, Sees (localChart b h) g ∧
      ∀ (H : Word X N → ℝ) {B : ℝ}, 0 < B → (∀ x, |H x| ≤ B) → Edge b n H →
        |p.mean (fun x => (F x - g x) * H x)| ≤ M * B * ε := by
  obtain ⟨g,hs',hg⟩ := hs (fun x => F x/M)
    (fun x => by rw [abs_div,abs_of_pos hM,div_le_one hM]; exact hf _)
    (fun x y e => congrArg (· / M) (hF x y e))
  refine ⟨fun x => M*g x,fun _ _ e => congrArg (M * ·) (hs' e),?_⟩
  intro H B hB hb hH
  have he := hg (fun x => H x/B)
    (fun x => by rw [abs_div,abs_of_pos hB,div_le_one hB]; exact hb _)
    (fun x y e ha => congrArg (· / B) (hH x y e ha))
  have ht (x) : (F x - M * g x) * H x =
      M*B*((F x/M - g x) * (H x/B)) := by field_simp
  rw [funext ht,p.mean_const_mul,abs_mul,abs_of_pos (mul_pos hM hB)]
  exact mul_le_mul_of_nonneg_left he (mul_pos hM hB).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
