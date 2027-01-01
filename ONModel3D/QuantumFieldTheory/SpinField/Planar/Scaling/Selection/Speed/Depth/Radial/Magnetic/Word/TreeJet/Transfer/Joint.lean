module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Band.Tree.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Ring.Tree

/-! Realize local and wall functions on the original spin sample with the actual private report. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Transfer

open Critical Filter MeasureTheory ProbabilityTheory NonGaussian StatisticalMechanics
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Recovery.Letter (Sensor Word)
open Recovery.Layer.Band (domain)
open Recovery.Layer.Band.Tree (coins coins_mass)
open Stress.Fixed.Gap.Report (Test)
open scoped Topology Classical ProbabilityTheory

local notation "Ω" => SpinConfiguration 2
variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {o : Site} {L m n : ℕ} (Q : Sensor A o L) (ν : ProbabilityMeasure Ω)

local notation "W" => Word A n
local notation "μ" => ν.toMeasure ⊗ₘ coins Q (box n)

def value (X : W → Observable) (p : Ω × W) := X p.2 p.1

theorem value_measurable {X : W → Observable} (hx : ∀ y, Measurable (X y)) :
    Measurable (value X) :=
  measurable_from_prod_countable_left hx

theorem average {f : Ω × W → ℝ} {B : ℝ} (hf : Test f B) :
    (∫ p, f p ∂μ) = ∑ y : W, ∫ σ, Q.weight y σ * f (σ,y) ∂ν.toMeasure := by
  rw [Measure.integral_compProd (hf.integrable _)]
  have hi (y : W) (_ : y ∈ Finset.univ) :
      Integrable (fun σ => Q.weight y σ * f (σ,y)) ν.toMeasure :=
    ((Q.weight_test y).mul (hf.comp measurable_prodMk_right)).integrable _
  rw [← integral_finsetSum _ hi]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  dsimp only
  rw [integral_fintype Integrable.of_finite]
  exact Finset.sum_congr rfl fun y _ => by rw [coins_mass,smul_eq_mul]; rfl

variable {X Z : Word A n → Observable} (hx : ∀ y, Measurable (X y)) (hz : ∀ y, Measurable (Z y))

theorem joint :
    Recovery.Letter.Joint Q ν (μ) (value X) (value Z) Prod.snd
      (fun y => Kernel.deterministic (X y) (hx y))
      (fun y => Kernel.deterministic (Z y) (hz y)) := by
  refine ⟨fun _ => inferInstance,fun _ => inferInstance,?_⟩
  intro y D hD
  let T := ({y} : Set W) ×ˢ D
  let f (p : Ω × W) := (p.2,value X p,value Z p)
  have hm : Measurable f := measurable_snd.prodMk
    ((value_measurable hx).prodMk (value_measurable hz))
  have hs : MeasurableSet T := (measurableSet_singleton _).prod hD
  have h : Test (T.indicator (1 : W × ℝ × ℝ → ℝ)) 1 := by
    refine ⟨measurable_one.indicator hs,fun p => ?_⟩
    by_cases hp : p ∈ T <;> simp [hp]
  erw [← integral_indicator_one hs,integral_map hm.aemeasurable h.1.aestronglyMeasurable,
    average Q ν (h.comp hm),Finset.sum_eq_single_of_mem y (Finset.mem_univ _)]
  · refine integral_congr_ae (.of_forall fun σ => ?_)
    simp only [Function.comp_apply,T,f,value,Kernel.prod_apply,Kernel.deterministic_apply,
      Measure.dirac_prod_dirac,measureReal_def,Measure.dirac_apply' _ hD]
    by_cases hd : (X y σ,Z y σ) ∈ D <;> simp [hd]
  intro j _ hj
  simp [T,f,hj]

def model (hx' : ∀ y, DependsOn (X y) (Block.region o L (box m) : Set Site))
    (hz' : ∀ y, DependsOn (Z y) (Block.region o L (domain n) : Set Site)ᶜ) :
    Recovery.Letter.Model ν (μ) (value X) (value Z) Prod.snd m 1 where
  origin := o
  radius := L
  sensor := Q
  left y := Kernel.deterministic (X y) (hx y)
  right y := Kernel.deterministic (Z y) (hz y)
  joint := joint Q ν hx hz
  near y := fun _ _ he => congrArg Measure.dirac (hx' y he)
  far y := fun _ _ he => congrArg Measure.dirac (hz' y he)
  small := fun v _ => (le_abs_self _).trans ((Q.average_test n v).mean _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Transfer
end
