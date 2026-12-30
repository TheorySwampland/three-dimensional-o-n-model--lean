module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Maximum.Lower.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Maximum.Lower.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Lower

/-! A large heated point measurement supplies the unshifted lower bound at a fixed inner width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Maximum

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Stress
open Stress.Fixed (Observable IsBoundedObservable)
open Detect (Row)
open NonGaussian (betaChi)
open NonGaussian.Bridge.Arm (readCharge)
open Length.Weak (level level_pos level_sq)
open Heat (cosine)
open Truncate (Strong high high_nonneg)
open Truncate.IR (response shiftedRead)
open scoped Topology

variable {β C B N D δ ε : ℝ} {μ : Collision.State} {a b x y z : Site}
    {R r T n J k : ℕ} {l : Observable → ℝ}

open QFTInfra.Foundation (Point)
open Heat.Kernel (mesh index)
open Infrared.Correlation (interior geometry)
open Infrared.Correlation renaming outer → exterior

variable {u : ℕ → ℕ} {s : ℝ} {v w : Point 2}

def coupling (ν : Collision.State) (n : ℕ) := temperature betaChi (Unit.T ν) n 1

def state (ν : Collision.State) (n : ℕ) := Reheat.row (Unit.T ν) 1 n

structure Seed (ν : Collision.State) (s A : ℝ) (k n : ℕ) (a b : Site) : Prop where
  shell : Shell s n a b
  lower : ∀ C ≥ (0:ℝ), Strong (coupling ν n) 128 (outer (state ν n) (dipole a b)) (k*n) C →
    s^(-(47:ℝ)/16) / A ≤ strength (coupling ν n) (outer (state ν n) (dipole a b)) (k*n)

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}
    {P Q : FieldLaw 2} {η : ℝ}

theorem seeds (b : Insertion.Base ν S hS p) (h : HeatedLimit ν S p (Unit.T ν) 1 u Q P)
    (hz : Tendsto (fun i => rate betaChi (Unit.T ν) m (u i) 1) atTop (𝓝 0))
    (hg : Reheat.Strict (Reheat.profile P) η) (hL : Large P) :
    ∃ k : ℕ, 1 ≤ k ∧ ∃ A > (0:ℝ), ∃ᶠ s : ℝ in atTop,
      ∀ᶠ i in atTop, ∃ a b, Seed ν s A k (u i) a b := by
  obtain ⟨r,⟨hr,hr'⟩,hd⟩ := (hL.and_eventually separated).exists
  obtain ⟨k,hk⟩ := exists_nat_gt r
  have hk' : 0 < k := Nat.cast_pos.mp (hr.trans hk)
  obtain ⟨A,hA,hprice⟩ := inner_price b
  have hT := b.recovers.tendsto_T b.free b.nonzero
  have hA' : Heat.Separated exterior :=
    ⟨geometry.outer.1.1,geometry.outer.2.1,geometry.apart_outer⟩
  have hh := Heat.readings_of_heated b.free hS b.nonzero h hT zero_le_one hz hg.relative
    geometry.inside geometry.apart_inner geometry.distant.outside hA' hr
  refine ⟨3*k,by omega,A,hA,(hr'.and_eventually hh).mono ?_⟩
  rintro s ⟨⟨_,⟨hs,γ,Z,hZ,rfl⟩,hv⟩,hs'⟩
  have ht : Tendsto (fun i : ℕ => (i,Z)) atTop (atTop ×ˢ 𝓝 Z) :=
    tendsto_id.prodMk tendsto_const_nhds
  have ht' := (((hs' hs γ).1.word Z hZ).comp ht).abs
  rw [Heat.pointResponse,dite_eq_left hs] at ht'
  have hb := Reheat.eventually_band hT zero_le_one h.strict.tendsto_atTop
  filter_upwards [hb,h.strict.tendsto_atTop.eventually hprice,
    shell h.strict h.pos ⟨s,hs⟩ hZ.2.1 hZ.2.2,
    inner_location h.strict h.pos ⟨r,hr⟩ hd hk hZ,ht'.eventually_const_le hv]
    with i hi hp houter hinner hi'
  refine ⟨_,_,houter,fun C hC hc => ?_⟩
  have hμ : Row (coupling ν (u i)) (state ν (u i)) := ⟨hi,rfl⟩
  have h₁ : u i ≤ k*u i := Nat.le_mul_of_pos_left _ hk'
  have h₂ : 2*(k*u i)+1 ≤ 3*k*u i := by
    have := h.pos i
    rw [mul_assoc]
    omega
  have h₃ := hp (h.pos i) _ _ hμ _ _ h₁ h₂ _ hinner.1 _ hinner.2.1 hinner.2.2
  refine lower_strength hA hC hc h₂ hinner.1 hinner.2.1 h₃ ?_
  simp only [Function.comp_apply,Heat.Kernel.response,outer_response] at hi'
  exact hi'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Maximum
end
