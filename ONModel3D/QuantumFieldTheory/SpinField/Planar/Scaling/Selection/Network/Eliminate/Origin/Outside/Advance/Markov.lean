module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside.Advance.Vector
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Clock
import ONModel3D.StatisticalMechanics.Stiffness.Markov.Result
import Mathlib.Tactic.FinCases

/-! Predicting an exterior observable from a farther plane advances
its vector by the actual physical lattice transfer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside

open MeasureTheory StatisticalMechanics CenterPlane NonGaussian
open Stress.Fixed (IsBoundedObservable)
open Stiffness.Markov (level lower upper reindex)
open Recovery.Plane (face face_le)
open Equator.Loop.Time
open UniqueCFT.Entropy.Kosaki (complexVector)

local notation "Config" => SpinConfiguration 2
variable {ν : ProbabilityMeasure Config}

theorem turn_shift (h s : ℕ) (X : Config → ℝ) :
    (X ∘ reindex (turn (h+s))) = (X ∘ reindex (turn h)) ∘ shift (Pi.single 0 (s : ℤ)) := by
  funext σ
  apply congrArg X
  funext y
  change σ (turn (h+s) y) = σ ((Pi.single 0 (s : ℤ) : Site) + turn h y)
  apply congrArg σ
  funext i
  fin_cases i <;> simp [turn_apply]
  omega

private theorem prediction_advance (hν : IsFreeBoundaryState betaChi ν) {r : ℕ}
    (h s : ℕ) (X : Config → ℝ) (hX : IsBoundedObservable X)
    (hD : DependsOn X (box r : Set Site)) (hr : r ≤ h) :
    ν.toMeasure[X ∘ reindex (turn (h+s)) | face] =ᵐ[ν.toMeasure]
      ν.toMeasure[(ν.toMeasure[X ∘ reindex (turn h) | face]) ∘ shift (Pi.single 0 (s : ℤ)) | face] := by
  let F := X ∘ reindex (turn (h+s))
  have hF := (turn_memLp ν (h+s) hX).integrable one_le_two
  have hFm : StronglyMeasurable[observed 2 (upper 0 (s : ℤ))] F :=
    (measurable_observed (hX.1.comp (turn_embedding (h+s)).measurable) (turn_depends hD hr s)).stronglyMeasurable
  have hI : ν.toMeasure[F | observed 2 (lower 0 (s : ℤ))] =ᵐ[ν.toMeasure]
      ν.toMeasure[F | observed 2 (level 0 (s : ℤ))] :=
    Stiffness.Markov.given_lower NonGaussian.Threshold.betaChi_pos (Recovery.Plane.phase hν) 0 (s : ℤ) hF hFm
  have hface : face ≤ observed 2 (lower 0 (s : ℤ)) := observed_mono fun y hy => by
    change y 0 ≤ (s : ℤ)
    rw [show y 0 = 0 from hy]
    exact Int.natCast_nonneg _
  have hfirst : ν.toMeasure[F | face] =ᵐ[ν.toMeasure]
      ν.toMeasure[ν.toMeasure[F | observed 2 (level 0 (s : ℤ))] | face] :=
    (condExp_condExp_of_le (μ := ν.toMeasure) (f := F) hface (observed_le 2 _)).symm.trans (condExp_congr_ae hI)
  let e : Equiv.Perm Site := Equiv.addLeft (Pi.single 0 (s : ℤ))
  have he (y : Site) : e y ∈ level 0 (s : ℤ) ↔ y ∈ level 0 0 := by
    change ((Pi.single 0 (s : ℤ) : Site) + y) 0 = (s : ℤ) ↔ y 0 = 0
    simp
  have hs : ν.toMeasure[F | observed 2 (level 0 (s : ℤ))] =ᵐ[ν.toMeasure]
      (ν.toMeasure[X ∘ reindex (turn h) | face]) ∘ shift (Pi.single 0 (s : ℤ)) := by
    dsimp only [F]
    rw [turn_shift]
    exact Stiffness.Markov.condExp_reindex e (Thermal.Bond.shift_preserves hν _) he
      ((turn_memLp ν h hX).integrable one_le_two)
  exact hfirst.trans (condExp_congr_ae hs)

theorem advance (hν : IsFreeBoundaryState betaChi ν) {r : ℕ} (h : ℕ)
    (X : Config → ℝ) (hX : IsBoundedObservable X) (hD : DependsOn X (box r : Set Site))
    (hr : r ≤ h) (k : ℕ) :
    V ν (h+2*k) X hX = (Light.Plane.step hν ^ k) (V ν h X hX) := by
  let s : ℕ := 2*k
  let t := shift (N := 2) (Pi.single 0 (s : ℤ))
  let g := ν.toMeasure[X ∘ reindex (turn h) | face]
  have hg : MemLp g 2 ν.toMeasure := (turn_memLp ν h hX).condExp one_le_two
  have ht : MeasurePreserving t ν.toMeasure ν.toMeasure := Thermal.Bond.shift_preserves hν _
  have hgt := hg.comp_measurePreserving ht
  have hv : Light.Plane.timeTranslate hν (s : ℤ) (V ν h X hX).val =
      complexVector (hgt.toLp (g ∘ t)) := by
    apply Lp.ext
    exact (Light.Plane.timeTranslate_ae hν (s : ℤ) _).trans
      ((ht.quasiMeasurePreserving.ae_eq_comp (V_ae ν h X hX)).trans (complex_toLp_ae hgt).symm)
  rw [Light.Plane.level hν (V ν h X hX) k]
  change V ν (h+s) X hX = (lpMeas ℂ ℂ face 2 ν.toMeasure).orthogonalProjectionOnto
    (Light.Plane.timeTranslate hν (s : ℤ) (V ν h X hX).val)
  rw [hv]
  apply Subtype.ext
  apply Lp.ext
  exact (V_ae ν (h+s) X hX).trans
    (((prediction_advance hν h s X hX hD hr).fun_comp Complex.ofReal).trans (face_project_real_ae hgt).symm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside
end
