module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Single.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Ring.Cover.Single

/-! For the surviving outer leg, undo the conditional expectation
against the interior. The resulting continuous observable is supported
in the entire exterior, as allowed by the angular comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Single

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open XY.Current (internalBonds mem_internal)
open Thermal.Ring (inner radius)
open Thermal.Ring.Lattice (band coupling state)
open Wall (Geometry)

open Stress.Fixed (IsBoundedObservable)
open NonGaussian (betaChi)
open Wall (Observable nearScale farScale vacuum)
open Bond (Sample)

variable {B K n : ℕ} {p : Wall.Pair} {d C b : ℝ} {H : Observable}

def survivor (p : Wall.Pair) (B K : ℕ) (d : ℝ) (e : Bool) : Observable :=
  if e then farScale B d • p.Y else nearScale B K d • p.front

theorem survivor_nonneg (p : Wall.Pair) (B K : ℕ) (d : ℝ) (e : Bool)
    (σ : SpinConfiguration 2) : 0 ≤ survivor p B K d e σ := by
  cases e
  · exact mul_nonneg (show 0 ≤ nearScale B K d by unfold nearScale Ring.inner; positivity)
      (p.front_nonneg σ)
  · exact mul_nonneg (show 0 ≤ farScale B d by unfold farScale; positivity) (p.far_nonneg σ)

theorem survivor_depends (p : Wall.Pair) (B K : ℕ) (d : ℝ) (e : Bool) :
    DependsOn (survivor p B K d e) (remaining p e) := by
  cases e
  · exact fun _ _ h => congrArg (nearScale B K d * ·)
      (p.front_depends fun _ hx => h _ (Finset.mem_sdiff.mp hx).1)
  · exact fun _ _ h => congrArg (farScale B d * ·) (p.far h)

theorem outer_leg (hD : DependsOn H (p.D : Set Site)) (a : ℝ) :
    (∫ σ, a * p.back σ * H σ ∂vacuum) =
      ∫ σ, a * p.Y σ * H σ ∂vacuum := by
  simp only [mul_assoc, integral_const_mul]
  simp_rw [mul_comm _ (H _)]
  exact congrArg (a * ·) (p.pull_back hD).symm

theorem second_bonds (B K n : ℕ) : bonds B K n false = Cover.second B n := by
  unfold bonds depth Cover.second Stress.Fixed.Construction.WallGate.Door.cuts
  rw [ite_eq_right (by decide : ¬ false = true), show 4 * (4 * B * n) = 16 * B * n by ring]

theorem critical (hg : Geometry p B K n) (hw : Cover p B K n d C)
    (hd : DependsOn H p.region) (hp : ∀ σ, 0 ≤ H σ) (e : Bool) :
    (∫ σ, (nearScale B K d * p.front σ) * (farScale B d * p.back σ) * H σ ∂vacuum) ≤
      C * ∫ σ, Cover.density (bonds B K n e) σ * (survivor p B K d e σ * H σ) ∂vacuum := by
  let F := survivor p B K d false
  let G := survivor p B K d true
  have hF : DependsOn (⇑(F * H)) (p.D : Set Site) := by
    intro σ τ h
    exact congrArg₂ (· * ·)
      (survivor_depends p B K d false fun _ hx => h _ (p.nested hx))
      (hd fun _ hx => h _ hx.1)
  have hG : DependsOn (⇑(G * H)) (p.A : Set Site)ᶜ := by
    intro σ τ h
    exact congrArg₂ (· * ·)
      (survivor_depends p B K d true fun _ hx => h _
        (fun ha => hx (p.nested (subset_neighborhood p.A ha))))
      (hd fun _ hx => h _ hx.2)
  have he : (∫ σ, (nearScale B K d * p.front σ) * (farScale B d * p.back σ) * H σ ∂vacuum) =
      ∫ σ, farScale B d * p.back σ * (F * H) σ ∂vacuum :=
    integral_congr_ae (.of_forall fun σ => by
      dsimp only
      rw [mul_comm (nearScale B K d * p.front σ), mul_assoc]
      rfl)
  rw [he]
  cases e
  · rw [second_bonds]
    exact hw.second_cut hg (.of_continuous (F * H).continuous)
      (fun σ => mul_nonneg (survivor_nonneg _ _ _ _ _ _) (hp σ)) hF
  · rw [outer_leg hF]
    refine le_trans (le_of_eq ?_) (hw.first_cut (.of_continuous (G * H).continuous)
      (fun σ => mul_nonneg (survivor_nonneg _ _ _ _ _ _) (hp σ)) hG)
    exact integral_congr_ae (.of_forall fun σ => mul_left_comm _ _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Single
end
