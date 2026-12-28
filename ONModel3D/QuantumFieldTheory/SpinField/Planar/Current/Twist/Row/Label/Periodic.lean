module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Region.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Four.Word
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Ordinary
import ONModel3D.StatisticalMechanics.FixedCenter.Four.Word.Identity

/-! Every fixed physical Fourier word on the torus is bounded by
its critical free value up to a prescribed error. The field is
removed only after the volume limit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Periodic

open Filter MeasureTheory NonGaussian Threshold StatisticalMechanics
open Susceptibility.Average PhaseDiagram
open PhaseDiagram.Threshold (Side Cube project)
open PhaseDiagram.Decay.Growth (table)
open FixedCenter.Large.Response (mean_shift)
open Current.Field (rotor rotor_spin)
open Current.Field.Trail (word word_div word_limit)
open Region (place graph)
open scoped Topology

theorem field_le {V E : Type} [Fintype V] [Fintype E] (R : Rotor V E) (p : XY.Charge V) :
    XY.fourier R.base.charge R.base.coupling p ≤ R.read p := by
  rw [← R.base.weaken_one, ← Row.zero_field R, R.base.weaken_one]
  refine FixedCenter.Four.Word.fourier_mono _ ?_ (B := R.rate) ?_ _
  · rintro (e | i)
    · exact R.ferro e
    · exact le_rfl
  rintro (e | i)
  · exact le_rfl
  exact R.field i

variable {h : ℝ} {L : Side}

theorem translated (hh : 0 ≤ h) (z : Cube L) (P M : Multiset Site) :
    (rotor L hh).read (word (place z) P / word (place z) M) =
      (rotor L hh).read (word (project L) P / word (project L) M) := by
  let p := word (project L) P / word (project L) M
  let F (σ : Cube L → Spin 2) := XY.re (p (XY.points (Cube L) σ))
  have hp : Continuous (XY.points (Cube L)) :=
    continuous_pi fun x => XY.point.continuous.comp (continuous_apply x)
  have hf : Continuous F := XY.continuous_re.comp ((map_continuous p).comp hp)
  rw [Rotor.read_spin, Rotor.read_spin, rotor_spin]
  refine Eq.trans ?_ (mean_shift betaChi (project L) 0 h hf z)
  refine congrArg _ (funext fun σ => ?_)
  simp only [F, p, XY.re, word_div, place, torusShift, add_comm _ z]

theorem limit (P M : Multiset Site) :
    Tendsto (fun h : ℝ => table 0 1 (Current.Field.state h) P M) (𝓝[>] 0)
      (𝓝 (table 0 1 (XY.freeState betaChi) P M)) := by
  have hb := state_of_free free_at_chi
  have he := stationary_eq_isotropic_of_zero betaChi_pos hb.zero hb.stationary hb.gibbs
  rw [he]
  exact Decay.Growth.Chain.tendsto_table
    (Susceptibility.Kernel.removal (by decide) betaChi_pos hb.zero (ExternalField.unit 0)) 0 1 P M

theorem eventual_word (P M : Multiset Site) {A : ℝ}
    (hA : table 0 1 (XY.freeState betaChi) P M < A) :
    ∀ᶠ L : Side in atTop, ∀ z : Cube L, XY.fourier (Region.graph L).charge (Region.graph L).coupling
      (word (place z) P / word (place z) M) ≤ A := by
  have ht := (limit P M).eventually_lt_const hA
  obtain ⟨h,hh,h₁⟩ := ((show ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h from self_mem_nhdsWithin).and ht).exists
  filter_upwards [(word_limit hh P M).eventually_lt_const h₁] with L he z
  refine (field_le (rotor L hh.le) (word (place z) P / word (place z) M)).trans ?_
  rw [translated]
  exact he.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Periodic
