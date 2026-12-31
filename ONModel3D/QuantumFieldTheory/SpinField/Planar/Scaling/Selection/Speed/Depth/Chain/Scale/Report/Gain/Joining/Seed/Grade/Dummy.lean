module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Grade.Reserve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Mix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Trial.Calibration.Mean

/-! The unused letter at each mixed site is a uniform coin. A common
choice of these coins suffices for every comparison, with no
increase in the expected cost. -/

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

def replace (S : Set Site) (y z : Word (F × C) N) : Word (F × C) N :=
  fun i => if i.val ∈ S then ((y i).1,(z i).2) else ((z i).1,(y i).2)

omit [Fintype F] [Fintype C] [Nonempty F] [Nonempty C] in
theorem twice (S : Set Site) (y z : Word (F × C) N) :
    replace S (replace S y z) (replace S z y) = y := by
  funext i
  by_cases h : i.val ∈ S <;> simp [replace,h]

def exchange (S : Set Site) : Equiv.Perm (Word (F × C) N × Word (F × C) N) where
  toFun q := (replace S q.1 q.2,replace S q.2 q.1)
  invFun q := (replace S q.1 q.2,replace S q.2 q.1)
  left_inv _ := Prod.ext (twice ..) (twice ..)
  right_inv _ := Prod.ext (twice ..) (twice ..)

theorem paid (P : Sensor F 0 L) (Q : Sensor C 0 L) (S : Set Site) (y z : Word (F × C) N) :
    (mix P Q S).weight (replace S y z) = (mix P Q S).weight y := by
  funext σ
  change (∏ j : ↥(box N), ((mix P Q S).read σ j.val).mass (replace S y z j)) =
    (∏ j : ↥(box N), ((mix P Q S).read σ j.val).mass (y j))
  refine prod_congr rfl fun j _ => ?_
  by_cases h : j.val ∈ S
  · simp only [Tier.mix_in h,replace,ite_eq_left h]
  simp only [Tier.mix_out h,replace,ite_eq_right h]

theorem resampled (P : Sensor F 0 L) (Q : Sensor C 0 L) (S : Set Site) (y z : Word (F × C) N)
    (T : Finset Site) (σ : Ω) {f : Ω → ℝ} (hf : Measurable f) :
    (∫ τ, f τ ∂(resample (mix P Q S) (replace S y z) T σ).toMeasure) =
    ∫ τ, f τ ∂(resample (mix P Q S) y T σ).toMeasure := by
  rw [resample_mean hf,resample_mean hf,part,part,paid]

variable [MeasurableSpace F] [MeasurableSpace C] [MeasurableSingletonClass F]
    [MeasurableSingletonClass C] {p : Reference.Letters (F × C)}
    {Z : Word (F × C) N × Ω → ℝ} {B : ℝ}

def change (S : Set Site) (z : Word (F × C) N) (q : Word (F × C) N × Ω) :=
  (replace S q.1 z,q.2)

omit [Nonempty F] [Nonempty C] in
theorem changed (hZ : Check Z B) (S : Set Site) (z : Word (F × C) N) :
    Check (Z ∘ change S z) B :=
  hZ.comp (((measurable_of_finite (fun y => replace S y z)).comp measurable_fst).prodMk measurable_snd)

theorem summed (hr : (mix P Q S).Records ν (words p N)) (hZ : Check Z B) :
    (∑ z, ∫ q, Z (change S z q) ∂samples ν p (mix P Q S) N) =
      ∑ _z : Word (F × C) N, ∫ q, Z q ∂samples ν p (mix P Q S) N := by
  let G (q : Word (F × C) N × Word (F × C) N) :=
    Reference.entries p (box N) q.2 * ∫ σ, Z (q.2,σ) ∂(mix P Q S).posterior ν N q.2
  let H (q : Word (F × C) N × Word (F × C) N) :=
    Reference.entries p (box N) q.2 * ∫ σ, Z (replace S q.2 q.1,σ) ∂(mix P Q S).posterior ν N q.2
  have h₁ : (∑ z, ∫ q, Z (change S z q) ∂samples ν p (mix P Q S) N) = ∑ q, H q := by
    rw [Fintype.sum_prod_type]
    exact sum_congr rfl fun z _ => Reflect.Trial.samples_integral ν p _ (changed hZ S z)
  have h₂ : (∑ _z : Word (F × C) N, ∫ q, Z q ∂samples ν p (mix P Q S) N) = ∑ q, G q := by
    rw [Fintype.sum_prod_type]
    exact sum_congr rfl fun _ _ => Reflect.Trial.samples_integral ν p _ hZ
  rw [h₁,h₂]
  refine Fintype.sum_equiv (exchange S) _ _ fun q => ?_
  have hw (y : Word (F × C) N) : Reference.entries p (box N) y = (mix P Q S).mass ν y :=
    (words_atom p y).symm.trans (hr y)
  change H q = G (replace S q.1 q.2,replace S q.2 q.1)
  simp only [H,G,hw,(mix P Q S).posterior_mean,paid]

theorem choose (hr : (mix P Q S).Records ν (words p N)) (hZ : Check Z B) :
    ∃ z, (∫ q, Z (change S z q) ∂samples ν p (mix P Q S) N) ≤
      ∫ q, Z q ∂samples ν p (mix P Q S) N := by
  by_contra! h
  exact (summed hr hZ).not_gt (sum_lt_sum_of_nonempty univ_nonempty fun z _ => h z)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Grade
end
