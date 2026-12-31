module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Grade.Dummy

/-! Only the active halves of the mixed reports need to agree. The
chosen dummy table and all post-update means are simultaneous for
every possible test of the central spin cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Grade

open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal ProbabilityTheory
open Finset StatisticalMechanics NonGaussian Carrier
open Stress.Fixed.Construction.Mesh.Root
open Block (tile region index)
open Recovery.Letter (Sensor Word)
open Reflect.Trial (key samples)
open Recovery.Layer.Band (domain)
open Tier (mix)
local notation "Ω" => SpinConfiguration 2
local notation "Check" => Stress.Fixed.Gap.Report.Test

variable {F C : Type} [Fintype F] [Fintype C] [Nonempty F] [Nonempty C]
    {L N t : ℕ} {i : Site} {T : Finset Site} {S : Set Site}
    {P : Sensor F 0 L} {Q : Sensor C 0 L} {ν : ProbabilityMeasure Ω}

def Active (S : Set Site) (i : Site) (t : ℕ) (y z : Word (F × C) N) :=
  ∀ j : ↥(box N), j.val ∈ StatisticalMechanics.move i (box t) →
    (j.val ∈ S → (y j).1 = (z j).1) ∧ (j.val ∉ S → (y j).2 = (z j).2)

omit [Fintype F] [Fintype C] in
theorem Active.key_eq {y y' : Word (F × C) N} (h : Active S i t y y') (z : Word (F × C) N)
    (L : ℕ) {σ τ : Ω} (hT : StatisticalMechanics.move i (box t) ⊆ T) :
    key L t T i (replace S y z,σ) = key L t T i (replace S y' z,τ) := by
  refine Reflect.Trial.key_eq (fun j hj => ?_)
    (fun _ hx => ((mem_sdiff.mp hx).2 (hT (mem_sdiff.mp hx).1)).elim)
  by_cases hn : j ∈ box N
  · by_cases hs : j ∈ S
    · simp only [Carrier.extend,dite_eq_left hn,replace,ite_eq_left hs,(h ⟨j,hn⟩ hj).1 hs]
    simp only [Carrier.extend,dite_eq_left hn,replace,ite_eq_right hs,(h ⟨j,hn⟩ hj).2 hs]
  simp only [Carrier.extend,dite_eq_right hn]

variable [MeasurableSpace F] [MeasurableSpace C] [MeasurableSingletonClass F]
    [MeasurableSingletonClass C] {p : Reference.Letters (F × C)}
    {Z : Word (F × C) N × Ω → ℝ} {B : ℝ}

def Compares (P : Sensor F 0 L) (Q : Sensor C 0 L) (S : Set Site) (t : ℕ) (i : Site)
    (T : Finset Site) (Z : Word (F × C) N × Ω → ℝ) :=
  ∀ q q' : Word (F × C) N × Ω, Active S i t q.1 q'.1 →
    ∀ f : Ω → ℝ, Check f 1 → DependsOn f (tile 0 L i : Set Site) →
      (∫ ξ, f ξ ∂(resample (mix P Q S) q.1 T q.2).toMeasure) -
      (∫ ξ, f ξ ∂(resample (mix P Q S) q'.1 T q'.2).toMeasure) ≤ Z q + Z q'

theorem compare (hν : IsFreeBoundaryState betaChi ν) :
    ∃ δ₀ A c : ℝ, 0 < δ₀ ∧ 0 < A ∧ 0 < c ∧
      ∀ {F C : Type} [Fintype F] [Fintype C] [Nonempty F] [Nonempty C]
        [MeasurableSpace F] [MeasurableSpace C] [MeasurableSingletonClass F]
        [MeasurableSingletonClass C] {L N t : ℕ} {i : Site} {T : Finset Site} {S : Set Site}
        {P : Sensor F 0 L} {Q : Sensor C 0 L} {p : Reference.Letters (F × C)},
      (mix P Q S).Records ν (words p N) →
      (mix P Q S).Small N (StatisticalMechanics.move i (domain t)) δ₀ →
      16 ≤ t → StatisticalMechanics.move i (box t) ⊆ T → T ⊆ box N →
      ∃ Z : Word (F × C) N × Ω → ℝ, (∃ B, Check Z B) ∧
        (∫ q, Z q ∂samples ν p (mix P Q S) N) ≤ A*(1+(t:ℝ))^2*Real.exp (-(c*t)) ∧
        Compares P Q S t i T Z := by
  obtain ⟨δ₀,A,c,hd,hA,hc,hu⟩ := key_compare hν
  refine ⟨δ₀,A,c,hd,hA,hc,?_⟩
  intro F C _ _ _ _ _ _ _ _ L N t i T S P Q p hr hs ht hT hN
  have hi : i ∈ T := hT (Reflect.Trial.in_window.mpr fun _ => by simp)
  obtain ⟨Z,⟨B,hz⟩,_,hm,hp⟩ := hu hr hs ht hi hN
  obtain ⟨z,he⟩ := Grade.choose hr hz
  refine ⟨_,⟨B,changed hz S z⟩,he.trans hm,?_⟩
  intro q q' h f hf hv
  have hd := hp (change S z q) (change S z q') (h.key_eq z L hT) f hf hv
  simp only [change,resampled P Q S _ _ _ _ hf.1] at hd
  exact (le_abs_self _).trans hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Grade
end
