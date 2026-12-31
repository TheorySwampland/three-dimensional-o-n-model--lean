module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Lune.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Lune.Decay
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Taper.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Disk.Arm
import UniqueCFT.Conformal.WordVacuum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The cost of the pole tends to zero for a fixed latitude test,
using the arc price and the narrowing estimate on the same grid. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong

open Critical Critical.Interaction Filter MeasureTheory NonGaussian Set Real
open Loop (Weight patch)
open Loop.Time
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.PulseWord.Algebra (Vacuum)
open scoped Topology

variable {η : ℝ × ℝ → ℝ}

namespace Lune

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {G : Ground H} {ξ : ℝ → H} {F : ℝ → ℝ}
    {Δ : ℝ} {u : ℕ → ℝ} {V : Filter Light.Index}

theorem small (q : Lower.Source G u V) (hc : Corner.Circles G) (hr : Corner.Rotations G ξ)
    (g : Vacuum G.vacuum) (v : ∀ T, Vacuum (ξ T)) (hΔ : Δ < 3)
    (hw : Weight η) (hs : tsupport η ⊆ patch)
    (hn : Narrow G ξ F Δ) (ha : Hinge.Integrated G ξ F Δ) : SmallPole η G ξ F Δ := by
  obtain ⟨l₀,δ,C,hl₀,hδ,_,ha⟩ := ha
  obtain ⟨K,hk,hK⟩ := Refined.Latitude.test_bound hw
  let l := min l₀ (1/1000000)
  have hl : 0 < l := lt_min hl₀ (by norm_num)
  have ht := tendsto_rpow_atTop (show 0 < 1/(3-Δ) from one_div_pos.mpr (sub_pos.mpr hΔ))
  have hb := (tendsto_rpow_neg_atTop exponent_mem.1).comp ht
  intro ε hε
  filter_upwards [hn 48 exponent (by norm_num) exponent_mem 1,ha exponent exponent_mem,
    ht.eventually (eventually_gt_atTop 0),
    hb.eventually_lt_const (show (0:ℝ) < 1/1000000 by norm_num),
    hb.eventually_lt_const (show (0:ℝ) < l/1000000/200 by positivity),
    hb.eventually_lt_const (show (0:ℝ) < δ*l^2/3000 by positivity),
    ((price_zero C K hl).comp ht).eventually_lt_const hε] with T he hp hm hu hh hd hcost
  let m := T^(1/(3-Δ))
  have hm' : 0 < m := hm
  have hg : gap m ∈ smallWidth := ⟨rpow_pos_of_pos hm' _,hu⟩
  have hy : 200*gap m ≤ l/1000000 := (lt_div_iff₀' (by norm_num : (0:ℝ) < 200)).mp hh |>.le
  have hw' : 3000*gap m ≤ δ*l^2 := (lt_div_iff₀' (by norm_num : (0:ℝ) < 3000)).mp hd |>.le
  have he' := he (gap m) le_rfl (hg.2.le.trans (by norm_num))
  obtain ⟨β,hme,hi,hb',hc',hpaid⟩ := hp l ⟨hl,min_le_left ..⟩ (3000*gap m)
    (mul_pos (by norm_num) hg.1) hw'
  let d := 1/(m*gap m)^1
  have hd' : 0 ≤ d := (one_div_pos.mpr (pow_pos (mul_pos hm' hg.1) _)).le
  have ha' : (∫ u, β u) ≤ payment C l m := hc'
  obtain ⟨hi',hs'⟩ := total_bill hw hs hk hK hme hi hb' ha' d
  exact ⟨bill d β,hi',hs'.trans hcost.le,
    bounded q hc hr (v T) g he' hd' (min_le_right ..) hg hy hme hb' hpaid⟩

end Lune

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {P : FieldLaw 2}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)

theorem small_pole (hw : Weight η) (hη : tsupport η ⊆ patch) :
    OnSource hν hS hp P (SmallPole η) := by
  intro hP Δ hd hc t ht hl hz U hu W hW ρ hρ x X r ha G K hD hY
  have hv := narrow hν hS hp hP Δ hd hc t ht hl hz U hu W hW ρ hρ x X r K hD hY
  have he := integrated hν hS hp hP Δ hd hc t ht hl hz U hu W hW ρ hρ x X r K hD hY
  have hg := Corner.circles hν hS hp hP Δ hd hc t ht hl hz U hu W hW ρ hρ x X r K hD hY
  have hr := Disk.rotations hν hS hp hP Δ hd hc t ht hl hz U hu W hW ρ hρ x X r K hD hY
  let q := Rigid.Special.Axis.MagneticNet.Disk.source hν hS ha hl hz hu hW ht
    (fun n => Real.exp_neg (t n)) K
  let : TopologicalSpace.SeparableSpace
      (Light.Plane.Hilbert hν (Light.Plane.nested_le U hW) (ht.mono_left hu)) :=
    Recovery.Plane.Physical.separable hν hS ha hl hz hu hW ht fun n => Real.exp_neg (t n)
  exact Lune.small q hg hr (UniqueCFT.Entropy.PulseWord.Algebra.vacuum q.unit) (fun _ => UniqueCFT.Entropy.PulseWord.Algebra.vacuum (Sphere.vector_norm ..))
    (by linarith only [(prepare_dimension hν hS hp hP hd).2]) hw hη hv he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Strong
end
