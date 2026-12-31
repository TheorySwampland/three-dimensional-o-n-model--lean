module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Contradiction.Input
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Contradiction.Drift
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Contradiction.Calibration
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant.Far.Result
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Line.Result

/-! Both outer estimates use the detector selected from the same terminal
field law. The response of the original reference window calibrates the
determinant on the magnetic mesh, four times the peak radius. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Contradiction

open Filter PhaseDiagram Synchronous Projection Determinant
open Decay.Tensor (corner)
open QuantumFieldTheory.SpinField Critical Planar.Scaling
open NonGaussian (betaChi)
open NonGaussian.Threshold (free_at_chi)
open Equator.Rigid.Special (primaryLaws)
open Uniqueness (Realizes)

variable {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
  {s n N J : ℕ → ℕ} {F : ℕ → Determinant.Frame} {X : ℕ → Reading}
  {t : ℕ} {ρ δ c C : ℝ}

local notation "ν" => XY.freeState betaChi

theorem prepare (hd : Small.Density betaChi) (hS : IsRawField S) (hf : f ≠ 0)
    (hs : Tendsto s atTop atTop)
    (hX : ∀ᶠ i in atTop, DependsOn (X i) (box (s i) : Set Site) ∧
      E ν (X i) = 0 ∧ Positive (X i))
    (hi : Initial betaChi s X) (hp : Orbit.Peak (dyadic ν s X) ((2:ℝ)^ρ) n)
    (hm : ∀ᶠ i in atTop, ∀ y, (F i).X y = Line.moveBy (corner (mesh s n i) y)
      (insertion ν s n X i))
    (hu : Scale betaChi F (mesh s n))
    (hN : ∀ i, 0 < N i) (hR : ∀ i, mesh s n i = 4 * N i)
    (hJ : Tendsto J atTop atTop)
    (hA : Orbit.Approaches (Orbit.mesh_law ν S f N hN) J (primaryLaws ν S f))
    (ht : 2 ≤ t) (hδ : 11/4 < δ) (hδ' : δ < 95/32) (hgap : δ < ρ)
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 95/32)
    (href : Orbit.Reference (fun i => Orbit.profile ν hS f hN i t) J (t+1) ((2:ℝ)^δ) c C)
    (hQ : Q ∈ primaryLaws ν S f) (h : Realizes ν S f (mesh N J) Q)
    (hY : ∀ i, (F i).Y = Far.window ν hS f (h.pos i))
    (hH : ∀ i, (F i).H = cov ν (Orbit.reading ν hS f hN i t) (F i).Y) :
    Input betaChi F s n J X ρ ((2:ℝ)^δ) := by
  have hn : Tendsto N atTop atTop := by
    refine tendsto_atTop.mpr fun m => ?_
    filter_upwards [hu.grow.eventually_ge_atTop (4*m)] with i hi'
    rw [hR] at hi'
    omega
  obtain ⟨_,_,hy,hz⟩ := Far.prepare free_at_chi hS hf hN hn
    (lt_trans (by norm_num) hδ) hδ'.le hJ href hQ h hR hY hH
  have hD := Line.drift free_at_chi hS hf hN hn hJ hA hδ hδ' href hy
  exact ⟨hρ,hρ',Real.rpow_lt_rpow_of_exponent_lt one_lt_two hgap,hs,
    hX.mono fun _ h' => h'.1,hX.mono fun _ h' => h'.2,hi,hp,hm,hu,hD.four hR,hz,
    calibrated hd hS hf hN hR ht hu hz.denominator (.of_forall hH)⟩

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Contradiction
