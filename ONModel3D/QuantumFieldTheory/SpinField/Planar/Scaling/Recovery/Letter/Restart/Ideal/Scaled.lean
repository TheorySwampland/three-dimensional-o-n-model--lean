module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Ideal.Color
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Sphere.Projection
import Mathlib.Tactic.Ring

/-! A common lattice coefficient is used for both spin colors.
Exchange the colors before taking the field limit, so that all
coordinate estimates involve the same limiting row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart.Ideal

open MeasureTheory StatisticalMechanics Filter Critical NonGaussian Scaling Layer.Match
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Root.Block (center)
open UniqueCFT.Report (Law)
open scoped Topology
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {l : Filter ℕ} {D : ℕ → ℕ}
    {μ : FieldLaw 2} {A : Type} [Fintype A]
    {P Q : ∀ k, Sensor (A × Tag.Bits) 0 (D k)} {X Y : Fin 2 → Sphere.Row}

variable {I J : Type} [Fintype I] [Fintype J]
    (ψ : RealTest) (f : I → RealTest) (g : J → RealTest) (m : ℕ) (z Δ : ℝ)

open Sphere (remainder)

omit [Fintype I] [Fintype J] in
theorem scaled (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hl : Tendsto (fun k => law ν S (Pack.boxUnit hν) (Bump.mesh (D k))) l (𝓝 μ))
    (hP : ∀ j, Sphere.Visit ν S l D (fun k => Tag.average (P k) j) (X j))
    (hp : ∀ k, Tag.Aligned (D k) (P k).read)
    (hQ : ∀ j, Sphere.Visit ν S l D (fun k => Tag.average (Q k) j) (Y j))
    (hq : ∀ k, Tag.Aligned (D k) (Q k).read)
    (w : Site → ℝ) (ρ : ℝ) (j : Fin 2) :
    Tendsto (fun k => ∫ σ, (Layer.Match.coarse 0 (D k) m z (Tag.average (P k)) w j σ -
      ρ * Layer.Match.coarse 0 (D k) m z (Tag.average (Q k)) w j σ)^2 ∂ν.toMeasure) l
      (𝓝 (∫ ω, (∑ i ∈ box m, w i * (z *
        ((remainder (X 0) (Y 0) ρ).translate Δ (embed i)).apply ω))^2 ∂μ.toMeasure)) := by
  let a (i : Site) := w i * z
  let b (i : Site) := -ρ * a i
  have ht (j : Fin 2) := Restart.weighted hν hS hl (hP j) (hQ j)
    (fun k => (hp k).vector.continuous j) (fun k => (hq k).vector.continuous j) Δ (box m) a b
  let L (k) (j) := ∫ σ, (Layer.Match.coarse 0 (D k) m z (Tag.average (P k)) w j σ -
    ρ * Layer.Match.coarse 0 (D k) m z (Tag.average (Q k)) w j σ)^2 ∂ν.toMeasure
  have he (k) (j) : L k j = ∫ σ, (∑ i ∈ box m, (a i * Tag.average (P k) j
      (shift (center 0 (D k) i) σ) + b i * Tag.average (Q k) j
      (shift (center 0 (D k) i) σ)))^2 ∂ν.toMeasure := by
    refine integral_congr_ae (.of_forall fun σ => ?_)
    simp only [Layer.Match.coarse,blend,place,Finset.mul_sum,← Finset.sum_sub_distrib]
    refine congrArg (· ^ 2) (Finset.sum_congr rfl fun i _ => ?_)
    dsimp only [a,b]
    ring
  have hrot (k) : L k 0 = L k j := by
    have hc : Continuous fun σ => (Layer.Match.coarse 0 (D k) m z (Tag.average (P k)) w 0 σ -
        ρ * Layer.Match.coarse 0 (D k) m z (Tag.average (Q k)) w 0 σ)^2 := by
      refine (Continuous.sub ?_ (continuous_const.mul ?_)).pow 2
      · exact continuous_finsetSum _ fun _ _ => continuous_const.mul
          (continuous_const.mul (((hp k).vector.continuous _).comp (continuous_shift _)))
      exact continuous_finsetSum _ fun _ _ => continuous_const.mul
        (continuous_const.mul (((hq k).vector.continuous _).comp (continuous_shift _)))
    have hx (σ : Ω) (P : Sensor (A × Tag.Bits) 0 (D k)) (hP : Tag.Aligned (D k) P.read) :
        Layer.Match.coarse 0 (D k) m z (Tag.average P) w 0 (rotate (exchange 0 j) σ) =
        Layer.Match.coarse 0 (D k) m z (Tag.average P) w j σ := by
      refine Finset.sum_congr rfl fun i _ => ?_
      change w i * (z * Tag.average P 0 (PhaseDiagram.rotateConfig (exchange 0 j)
        (shift (center 0 (D k) i) σ))) = _
      rw [hP.vector.swap]
      rfl
    simpa only [hx _ _ (hp k),hx _ _ (hq k)] using ((Threshold.reflected hν).2.1.integral_rotate (exchange 0 j) hc).symm
  refine Tendsto.congr' (f₁ := fun k => L k 0) (.of_forall fun k => hrot k) ?_
  refine Tendsto.congr' (.of_forall fun k => (he k 0).symm) ?_
  have hval (ω : Field 2) (i : Site) :
      ((remainder (X 0) (Y 0) ρ).translate Δ (embed i)).apply ω =
        (((X 0).translate Δ (embed i)).apply ω - ρ *
        ((Y 0).translate Δ (embed i)).apply ω) := by
    change 1 * (((X 0).translate Δ (embed i)).apply ω) + -ρ *
      (((Y 0).translate Δ (embed i)).apply ω) = _
    ring
  convert ht 0 using 1
  refine congrArg nhds (integral_congr_ae (.of_forall fun ω => ?_))
  refine congrArg (· ^ 2) (Finset.sum_congr rfl fun i _ => ?_)
  dsimp only [a,b]
  rw [hval]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart.Ideal
end
