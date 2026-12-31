module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Density.Record
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Density.Response
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Dipole.Exchange.Local
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Correlation.Bump
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Lattice

/-! Exterior decay for a fixed neutral cosine at a regular temperature.
Only a subsequential field law is taken, after the growing sequence of
records has been chosen. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Density

open QuantumFieldTheory.SpinField Planar Planar.Scaling Thermal
open Critical Filter PhaseDiagram Synchronous
open NonGaussian (betaChi)
open Bond (State Observable)
open StatisticalMechanics

variable {ν : State} {q : XY.Charge Site} {ρ b : ℝ}

private theorem cosine_local (ν : State) (q : XY.Charge Site) :
    ∀ᶠ r in atTop, DependsOn (Line.center ν (cosine q)) (box r : Set Site) := by
  filter_upwards [box_tendsto.eventually (NonGaussian.Dipole.local_charge q)] with r h
  intro σ τ he
  have he' := h (XY.points Site σ) (XY.points Site τ) fun x hx =>
    congrArg XY.point (he x hx)
  simp only [Line.center,ContinuousMap.sub_apply,cosine_apply,ContinuousMap.smul_apply,
    ContinuousMap.one_apply,he']

private theorem bound_aux {S : LatticeFamily} {f : RealTest}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : f ≠ 0)
    (hreg : Response.Regular Response.Window.family b betaChi) (hb : 0 ≤ b)
    (hq : ∀ z : Circle, q (fun _ => z) = 1) (hρ : 0 < ρ) (hr : ρ < 3) :
    ∃ A : ℝ, ∀ t : ℝ, 1 ≤ t → t ^ ρ * Projection.D ν (Line.center ν (cosine q)) t ≤ A := by
  apply bound_of_height hρ.le
  by_contra! hh
  let X := Line.center ν (cosine q)
  have hK : 0 < ‖X‖ + 1 := by positivity
  have hX (σ : SpinConfiguration 2) : |X σ| ≤ ‖X‖ + 1 :=
    (X.norm_coe_le_norm σ).trans (le_add_of_nonneg_right zero_le_one)
  obtain ⟨j,hj,hm,ha⟩ := active_records hν hρ hK hX (cosine_local ν q) hh
  obtain ⟨k,hk,hjk⟩ := strictMono_subseq_of_tendsto_atTop hj
  have hs := (pow_right_strictMono₀ (by decide : (1:ℕ) < 2)).comp hjk
  obtain ⟨l,Q,hl,hQ,_⟩ := probe_extract hν hS hf
    (vanishing_reciprocal hs (fun i => by dsimp; positivity))
  have H : Uniqueness.Realizes ν S f (fun i => 2^(j (k (l i)))) Q :=
    ⟨hs.comp hl,fun i => by positivity,hQ⟩
  let p := Ultrafilter.of (atTop : Filter ℕ)
  have hp : (p : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have ht := (hk.comp hl).tendsto_atTop.mono_left hp
  exact no_record (r := fun i => k (l i) + 1) hν hS hf hreg hb hq H hp
    (hjk.comp hl).tendsto_atTop hρ hr hK (by positivity)
    ((tendsto_add_atTop_nat 1).comp ht) (fun L => ht.eventually (hm L)) (ht.eventually ha)

/-- A constant for one fixed local neutral cosine, uniform in the
real exterior radius. -/
theorem cosine_bound (hν : IsFreeBoundaryState betaChi ν)
    (hreg : Response.Regular Response.Window.family b betaChi) (hb : 0 ≤ b)
    (hq : ∀ z : Circle, q (fun _ => z) = 1) (hρ : 0 < ρ) (hr : ρ < 3) :
    ∃ A : ℝ, ∀ t : ℝ, 1 ≤ t → t ^ ρ * Projection.D ν (Line.center ν (cosine q)) t ≤ A := by
  have hf : Infrared.Correlation.bump 0 ≠ 0 := by
    obtain ⟨x,hx⟩ := Infrared.Correlation.bump_pos 0
    intro he
    rw [he] at hx
    exact lt_irrefl _ hx
  exact bound_aux hν (isLatticeField (N := 2) (fun _ => ⟨1,zero_lt_one⟩)) hf hreg hb hq hρ hr

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Density
