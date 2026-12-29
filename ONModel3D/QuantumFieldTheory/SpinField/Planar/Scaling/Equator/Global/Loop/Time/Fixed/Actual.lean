module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Join.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Recover.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Price
import Mathlib.Tactic.NormNum

/-! The angular budget at a fixed opening is a consequence of the
actual lattice loop test. This closes the fixed-angle input in
the quiet-window construction independently of the moving radii. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed

open MeasureTheory Real Set Filter StatisticalMechanics
open scoped Topology
open NonGaussian (betaChi)
open Plane (entropy)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {α p x : ℝ}

theorem cost (hν : IsFreeBoundaryState betaChi ν) (hp : p ∈ Ioc (0:ℝ) (1/384))
    (hx : exp x ≤ 1/16) : Cost (entropy ν) p x := by
  obtain ⟨_,_,_,_,_,hT,hn,ha,hK,hρ,hk⟩ := Recover.physical_of_price hν hp.1 hx
    (fun _ n _ hρ ha => Quiet.fixed_price hν hρ zero_lt_one hp.1 hx ha n)
  exact Join.cost hν hp hx hT hn ha hK hρ hk

theorem eventually_cost (hν : IsFreeBoundaryState betaChi ν) (hp : p ∈ Ioc (0:ℝ) (1/384)) :
    ∀ᶠ x in atBot, Cost (entropy ν) p x := by
  filter_upwards [tendsto_exp_atBot.eventually (gt_mem_nhds
    (show (0:ℝ) < 1/16 by norm_num))] with x hx
  exact cost hν hp hx.le

theorem table_bound (hν : IsFreeBoundaryState betaChi ν) (ha : α ∈ Ioo (0:ℝ) (1/64)) :
    ∃ p₀ ∈ Ioc (0:ℝ) (1/384), ∀ p ∈ Ioc (0:ℝ) p₀, ∀ z : ℝ, Table (entropy ν) α p z := by
  obtain ⟨p₀,h₀,h₁,h⟩ := table_of_cost hν ha
  exact ⟨p₀,⟨h₀,h₁⟩,fun p hp => h p hp (eventually_cost hν ⟨hp.1,hp.2.trans h₁⟩)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed
