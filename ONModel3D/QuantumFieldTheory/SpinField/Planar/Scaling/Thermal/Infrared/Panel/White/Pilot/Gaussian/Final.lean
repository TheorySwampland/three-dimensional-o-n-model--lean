module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Pilot.Gaussian.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Pilot.Gaussian.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.History.Separate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Cell.Containment

/-! The complete safe terminal history is simulated on the common Gaussian
strip report. The threshold depends on the fixed resolution parameters. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Pilot.Gaussian

open MeasureTheory StatisticalMechanics PhaseDiagram Filter
open Equator.Window Equator.Window.Ramp
open Equator.Window.Ramp.Budget.Plan.Scale
open Equator.Window.Ramp.Budget.Geometry
open Stress.Fixed.Construction.Displacement
open Stress.Fixed.Gap.Report (Test)
open Report.White.Predict (Coord)
open NonGaussian (boxSum)
open Screen (output)

local notation "Ω" => SpinConfiguration 2

theorem terminal (ht : Current.BoundedTwist) {α : ℝ} (ha : 0 < α) {J : ℕ} (hJ : 0 < J)
    (p : ℕ) (hp : 20 ≤ p) :
    ∀ᶠ N : ℝ in atTop, ∀ {b : Length.Band} {R : ℕ}
      (t : Power.Grid (XY.freeState b) R N), t.α = α → t.J = J → (R:ℝ)*m b ≤ 1 → t.Bounded →
      ∀ (g : Gap 0 R ∅), 1 / g.width ≤ N^t.β →
      ∀ (ω : t.Ω (t.U g ∅)) (z : t.Stops (t.U g ∅)), z ∈ t.safe ω (t.f-1) →
      ∀ (P : Finset Site), Disjoint P g.band → ∀ (f : Ω → ℝ), Test f 1 → DependsOn f (P : Set Site) →
      let ν := XY.freeState b
      let X := boxSum ν R
      let W := Belt.table (N^p) g.band
      ∃ Q : Report.Gaussian.Table (Coord W) → ℝ, Test Q 1 ∧
        t.benefitAt f ∅ (t.prior ω z t.f) ≤ 2*(∫ σ, f σ * output X W Q σ ∂ν.toMeasure) + N⁻¹ := by
  have hh : 0 < Equator.Window.Ramp.Budget.Plan.Scale.step J :=
    one_div_pos.mpr (Nat.cast_pos.mpr hJ)
  obtain ⟨k,hk,he⟩ := moment_order ha hh
  obtain ⟨C,hC,hgrid⟩ := grid ht k hk
  filter_upwards [final_cost hC he (sigma_pos ha hh) hp] with N hN
  intro b R t htα htJ hm hB g hg ω z hz P hP f hf hF ν X W
  let A := t.prior ω z t.f
  have hSep : Power.Grid.Record.Separated t A :=
    t.prior_separated ω (fun j hj => t.safe_mono ω (show j ≤ t.f-1 by omega) hz)
  have hAge (q : Site × ℕ) (hq : q ∈ A) : q.2 < t.f := (t.prior_origin ω hq).1
  have hWall (q : Site × ℕ) (hq : q ∈ A) :
      neighborhood (move q.1 (box (2*t.length q.2))) ⊆ t.parent q.1 q.2 := by
    obtain ⟨hi,a,ha,hc,_⟩ := t.prior_origin ω hq
    rw [hc]
    exact t.trial_neighborhood hi ω ha
  have hBand (q : Site × ℕ) (hq : q ∈ A) : t.parent q.1 q.2 ⊆ g.band := by
    obtain ⟨hi,a,_,hc,_⟩ := t.prior_origin ω hq
    rw [hc]
    exact (t.parent_middle g hg hi ω a).trans g.middle_band
  obtain ⟨Q,hQ,herr⟩ := hgrid t hm hB (N^p) (pow_pos t.size.base p) g.band P hP A hSep
    hAge hBand hWall f hf hF
  have hcore : t.U g ∅ ⊆ move 0 (box (2*R)) := by
    change core g ∅ t.w ⊆ _
    have hb : ball 0 R 2 = move 0 (box (2*R)) := by
      unfold ball
      rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, ← Nat.cast_mul, Nat.floor_natCast]
    rw [← hb]
    exact ((Finset.filter_subset _ _).trans Finset.sdiff_subset).trans
      (ball_mono ((sub_le_self _ (div_nonneg g.width_pos.le (by norm_num))).trans g.two))
  have hcard : (A.card : ℝ) ≤ 343*N^t.δ := by
    have hA := (t.prior_card ω z t.f).trans (Finset.card_le_univ (t.selected ω))
    exact (Nat.cast_le.mpr (hA.trans_eq (Fintype.card_coe _))).trans (t.size.candidates hcore)
  have hpw : N^t.δ ≤ N^(3:ℕ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le t.size.one (t.size.upper.trans (by norm_num))
  have hsize : (A.card:ℝ) ≤ 343*N^3 :=
    hcard.trans (mul_le_mul_of_nonneg_left hpw (by norm_num))
  have hcost := hN (A.card:ℝ) (Nat.cast_nonneg _) hsize
  rw [← htα, ← htJ] at hcost
  change 2*(A.card:ℝ) * (t.θ * √(C*N^3/N^p) + 3*C*t.θ^(2*k)) ≤ N⁻¹ at hcost
  exact ⟨Q,hQ,herr.trans (add_le_add le_rfl hcost)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Pilot.Gaussian
