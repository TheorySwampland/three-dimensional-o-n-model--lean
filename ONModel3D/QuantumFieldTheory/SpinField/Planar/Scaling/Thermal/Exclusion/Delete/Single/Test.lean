module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Single.Normalization
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Single.Survivor

/-! Test the critical one-wall comparison by the exact conditional
absence probability times the change of temperature. This gives the
bound against a single surviving wall at the new temperature. -/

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
open Ring.Lattice (shift continuous_shift)
open Current (standardCurvature)
variable {D : ℝ}

theorem prediction_depends (J : LatticeBond → ℝ) (B K n : ℕ) (j : Bool × Bool) :
    DependsOn (prediction J B K n j) (annulus B K n : Set Site) :=
  (crossing_local B K n (key j)).compl.chance_depends J

def temperatureWeight (K R : ℕ) (b : ℝ) : Observable :=
  ⟨_, (continuous_shift K R b).rexp⟩

theorem change_depends (hg : Geometry p B K n) (b : ℝ) :
    DependsOn (temperatureWeight K (radius B K n) b) p.region := by
  have hd := (shift_depends K (radius B K n) b).mono
    (show (band K (radius B K n) : Set Site) ⊆ p.region from
      Set.Subset.trans (show (band K (radius B K n) : Set Site) ⊆ annulus B K n
        from band_annulus hg) (annulus_region hg))
  exact fun _ _ h => congrArg Real.exp (hd h)

theorem heated_test (hg : Geometry p B K n) (hw : Cover p B K n d C) (hb : 0 ≤ b)
    (e : Bool) (j : Bool × Bool) :
    let P := state K (radius B K n) b
    let J := coupling K (radius B K n) b
    (∫ σ, (nearScale B K d * p.front σ) * (farScale B d * p.back σ) *
      prediction J B K n j σ ∂P.toMeasure) ≤
      C * ∫ σ, prediction J B K n j σ * survivor p B K d e σ *
        Cover.density (bonds B K n e) σ ∂P.toMeasure := by
  intro P J
  let R := radius B K n
  let H : Observable := ⟨_, (continuous_prediction (coupling_nonneg K R hb) hg j).fun_mul
    (temperatureWeight K R b).continuous⟩
  have hd : DependsOn H p.region := fun _ _ h => congrArg₂ (· * ·)
    ((prediction_depends J B K n j).mono (annulus_region hg) h) (change_depends hg b h)
  have hp (σ) : 0 ≤ H σ := mul_nonneg measureReal_nonneg (Real.exp_pos _).le
  have hu := critical hg hw hd hp e
  unfold P
  rw [heated, heated, ← mul_div_assoc, div_le_div_iff_of_pos_right (partition_pos K R b)]
  simp only [mul_assoc _ (prediction _ _ _ _ _ _)]
  refine hu.trans_eq (congrArg (C * ·) (integral_congr_ae (.of_forall fun σ => ?_)))
  change Cover.density (bonds B K n e) σ * (survivor p B K d e σ *
    (prediction J B K n j σ * Real.exp (shift K R b σ))) = _
  dsimp only
  ring

theorem read_survivor (hg : Geometry p B K n)
    (b d : ℝ) (e : Bool) (E : Bool → Set Sample) (M : Bool × Bool → Set Sample) :
    (p.trial B K d E M).read Prod.fst (law K (radius B K n) b) e =
      ∫ σ, survivor p B K d e σ ∂(state K (radius B K n) b).toMeasure := by
  rw [Trial.read, law, ← integral_map measurable_fst.aemeasurable
    (p.measurable e).aestronglyMeasurable, Bond.map_spin]
  cases e
  · rfl
  · rw [heated, heated]
    have hd : DependsOn (temperatureWeight K (radius B K n) b) (p.D : Set Site) :=
      (change_depends hg b).mono (show p.region ⊆ (p.D : Set Site) from fun _ hx => hx.1)
    exact congrArg (· / _) (outer_leg hd (farScale B d))

theorem estimate (hg : Geometry p B K n) (hr : Ready B K n)
    (hc : ∀ r : ℕ, 1 ≤ r → standardCurvature r ≤ C)
    (hw : Cover p B K n d D) (hD : 0 ≤ D)
    (hb : 0 ≤ b) (hb' : b ≤ betaChi) (E : Bool → Set Sample)
    (j : Bool × Bool) (e : Bool) :
    let a := p.trial B K d E (miss B K n)
    let P := law K (radius B K n) b
    (a.tilt Prod.fst P).real (a.miss j) ≤ D * price C ^ 3 * a.read Prod.fst P e := by
  intro a P
  let J := coupling K (radius B K n) b
  let w (σ : SpinConfiguration 2) := a.wall false σ * a.wall true σ
  have hm : Measurable w :=
    (p.measurable (B := B) (K := K) (d := d) (E := E) (M := miss B K n) false).mul
      (p.measurable true)
  have hn (σ) : 0 ≤ w σ := mul_nonneg (a.nonneg _ _) (a.nonneg _ _)
  have h := restored hg hr hc hb hb' e (survivor p B K d e).continuous
    (survivor_nonneg p B K d e) (survivor_depends p B K d e) j
  unfold a P
  rw [read_survivor hg, mul_assoc]
  change ((Bond.law J (state K (radius B K n) b)).toMeasure.withDensity
    (fun ω => ENNReal.ofReal (w ω.1))).real (miss B K n j) ≤ _
  rw [Bond.weighted_probability J _ (measurable_miss B K n j) hm hn]
  exact (heated_test hg hw hb e j).trans (mul_le_mul_of_nonneg_left h hD)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Single
end
