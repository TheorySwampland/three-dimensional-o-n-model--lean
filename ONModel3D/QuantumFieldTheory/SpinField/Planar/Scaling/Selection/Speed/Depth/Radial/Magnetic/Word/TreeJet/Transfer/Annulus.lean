module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Transfer.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Center

/-! Remove the independent filler by summing it out on every central fiber. -/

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


open Recovery.Layer.Band.Tree (outer panel extra glue extract extract_glue extra_glue glue_extract)
open UniqueCFT.Report (Law)
open Finset

def Estimate {I : Type} [Fintype I] (ν : ProbabilityMeasure Ω) (Y : I → Observable)
    (D E : Set Site) (e : ℝ) : Prop :=
  ∀ (X Z : I → Observable), (∀ y, Test (X y) 2) → (∀ y, Test (Z y) 1) →
    (∀ y, DependsOn (X y) D) → (∀ y, DependsOn (Z y) Eᶜ) →
    (∀ y, (∫ σ, Y y σ * X y σ ∂ν.toMeasure) = 0) →
    |∑ y, ∫ σ, Y y σ * X y σ * Z y σ ∂ν.toMeasure| ≤ e

def likelihood (m n : ℕ) (y : ↥(outer m n) → A) (σ : Ω) :=
  (panel Q (outer m n) σ).mass y

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] in
def split (h : m ≤ n) : Word A n ≃ Word A m × (↥(outer m n) → A) where
  toFun y := (extract h y,extra m y)
  invFun p := glue m n p.1 p.2
  left_inv := glue_extract h
  right_inv _ := Prod.ext (extract_glue h _ _) (extra_glue ..)

theorem annulus (hν : IsFreeBoundaryState betaChi ν) :
    ∃ δ C c : ℝ, 0 < δ ∧ 0 < C ∧ 0 < c ∧
      ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
        {o : Site} {L m n : ℕ} (P : Sensor A o L), m ≤ n → P.Small n (domain n) δ →
        Estimate ν (likelihood P m n) (Block.region o L (box m)) (Block.region o L (domain n))
          (8 * (C * (1+(n:ℝ))^2 * Real.exp (-(c*((n:ℝ)-m))))) := by
  obtain ⟨δ,C,c,hδ,hC,hc,ha⟩ := separated ν hν
  refine ⟨δ,C,c,hδ,hC,hc,?_⟩
  intro A _ _ _ o L m n P h hp X Z hx hz hi he hh
  let b := P.read (exterior 0) 0
  let R := Survey.neutral P b m
  let p := Law.array (fun _ : ↥(box m) => b)
  have hw (y : Word A n) (σ : Ω) : R.weight y σ =
      likelihood P m n (extra m y) σ * p.mass (extract h y) := by
    rw [Survey.neutral_weight P b h,Survey.filler_mass]
    rfl
  have hg (y : Word A n) : (∫ σ, R.weight y σ * X (extra m y) σ ∂ν.toMeasure) = 0 := by
    simp_rw [hw,mul_right_comm _ (p.mass _),integral_mul_const,hh,zero_mul]
  have h₀ := ha R (Survey.neutral_active P b hp m) (X ∘ extra m) (Z ∘ extra m)
    (fun y => hx _) (fun y => hz _) (fun y => hi _) (fun y => he _) hg
  let f (y) := ∫ σ, likelihood P m n y σ * X y σ * Z y σ ∂ν.toMeasure
  have hf (y : Word A n) :
      (∫ σ, R.weight y σ * X (extra m y) σ * Z (extra m y) σ ∂ν.toMeasure) =
        p.mass (extract h y) * f (extra m y) := by
    unfold f
    simp_rw [hw,mul_comm _ (p.mass _),mul_assoc,integral_const_mul]
  have htotal : (∑ y : Word A n, p.mass (extract h y) * f (extra m y)) = ∑ y, f y := by
    rw [← (split (A := A) h).symm.sum_comp, Fintype.sum_prod_type]
    simp only [split,Equiv.coe_fn_symm_mk,extract_glue h,extra_glue,← mul_sum,← sum_mul,
      p.total,one_mul]
  simp only [Function.comp_apply,hf,htotal] at h₀
  exact h₀

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Transfer
end
