module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Tagged
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An interior observable can be replaced by a function of the inner
outputs against every test that uses only outputs and exterior records. -/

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

variable {X A : Type} [Fintype X] [Fintype A] {m n N L : ℕ} {b : X → A}
    {D : Sensor X 0 L} {O : Sensor A 0 L} {ν : ProbabilityMeasure Ω}

open Real (exp)

def Shield (p : Law (Word X N)) (b : X → A) (m : ℕ) (h : box n ⊆ box N) (ε : ℝ) : Prop :=
  ∀ F : Word X N → ℝ, (∀ x, |F x| ≤ 1) →
    ReadsOn (fun i : ↥(box N) => i.val ∈ box m) F →
    ∃ g : Word A n → ℝ, ∀ H : Word X N → ℝ, (∀ x, |H x| ≤ 1) → Exterior b n H →
      |p.mean (fun x => (F x - g (innerOutput b h x)) * H x)| ≤ ε

theorem shield (hν : IsFreeBoundaryState betaChi ν) :
    ∃ δ C c : ℝ, 0 < δ ∧ 0 < C ∧ 0 < c ∧
    ∀ {X A : Type} [Fintype X] [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
      {m n N L : ℕ} {D : Sensor X 0 L} {O : Sensor A 0 L} {b : X → A},
      Reads D O b → ∀ h : box n ⊆ box N, 2*m+32 ≤ n → O.Small n (domain n) δ →
      Shield (field ν D (box N)) b m h (C * exp (-(c*n))) := by
  obtain ⟨δ,C,c,hδ,hC,hc,hs⟩ := Ladder.separation hν
  obtain ⟨E,hE,hd⟩ := power_decay 2 (half_pos hc)
  refine ⟨δ,C*E,c/2/2,hδ,by positivity,by positivity,?_⟩
  intro X A _ _ _ _ m n N L D O b hr h hn ho F hf hF
  let κ := fun _ : Site => hr.level
  have hm : (Ladder.through D κ).Small n (domain n) δ := by
    rw [show Ladder.through D κ = O from hr.through]
    exact ho
  let G : Table X A N → ℝ := fun z => F (Prod.fst ∘ z)
  have hG : ReadsOn (fun i : ↥(box N) => i.val ∈ (box m : Set Site)) G :=
    fun _ _ e => hF _ _ fun i hi => congrArg Prod.fst (e i hi)
  refine ⟨Ladder.guess D κ ν G,fun H hh hH => ?_⟩
  let J := fun (η : Word A n) (z : Table X A N) => H (patch hr.surjective η z)
  have he := hs D κ h (by omega : m+16 ≤ n) hm G J (fun _ => hf _) hG
    (fun _ _ => hh _) (fun η => patch_reads hr.surjective η H)
  let g : Word A n → ℝ := Ladder.guess D κ ν G
  let Z := fun z : Table X A N => (G z - g (Ladder.report h z)) * J (Ladder.report h z) z
  change |∑ z, Ladder.joint D (fun _ => hr.level) ν z * Z z| ≤ _ at he
  rw [hr.sum ν Z] at he
  have hz : (fun x => Z (weave x (b ∘ x))) =
      fun x => (F x - g (innerOutput b h x)) * H x :=
    funext fun x => congrArg ((F x - g (innerOutput b h x)) * ·) (hH.patch_eq hr.surjective h x)
  rw [hz] at he
  have ht : 2*(m:ℝ) ≤ n := by exact_mod_cast (show 2*m ≤ n by omega)
  calc
    _ ≤ C * (1+(n:ℝ))^2 * exp (-(c*((n:ℝ)-m))) := he
    _ ≤ C * ((1+(n:ℝ))^2 * exp (-(c/2*n))) := by
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr ?_) (by positivity)) hC.le
      nlinarith only [ht,hc]
    _ ≤ C * (E * exp (-(c/2/2*n))) := mul_le_mul_of_nonneg_left (hd n (Nat.cast_nonneg _)) hC.le
    _ = _ := (mul_assoc ..).symm

variable {p : Law (Word X N)} {h : box n ⊆ box N} {ε M B : ℝ} {F : Word X N → ℝ}

omit [Fintype A] in
theorem Shield.scale (hs : Shield p b m h ε) (hM : 0 < M) (hf : ∀ x, |F x| ≤ M)
    (hF : ReadsOn (fun i : ↥(box N) => i.val ∈ box m) F) :
    ∃ g : Word A n → ℝ, ∀ (H : Word X N → ℝ) {B : ℝ}, 0 < B → (∀ x, |H x| ≤ B) → Exterior b n H →
      |p.mean (fun x => (F x - g (innerOutput b h x)) * H x)| ≤ M * B * ε := by
  obtain ⟨g,hg⟩ := hs (fun x => F x/M)
    (fun x => by rw [abs_div,abs_of_pos hM,div_le_one hM]; exact hf _)
    (fun x y e => congrArg (· / M) (hF x y e))
  refine ⟨fun y => M*g y,?_⟩
  intro H B hB hb hH
  have he := hg (fun x => H x/B)
    (fun x => by rw [abs_div,abs_of_pos hB,div_le_one hB]; exact hb _)
    (fun x y e ha => congrArg (· / B) (hH x y e ha))
  have ht (x) : (F x - M * g (innerOutput b h x)) * H x =
      M*B*((F x/M - g (innerOutput b h x)) * (H x/B)) := by field_simp
  rw [funext ht,p.mean_const_mul,abs_mul,abs_of_pos (mul_pos hM hB)]
  exact mul_le_mul_of_nonneg_left he (mul_pos hM hB).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
