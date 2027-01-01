module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Fixed.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Comparison
import Mathlib.Tactic.Linarith

/-! A fixed positive exponential-window rate suffices for
vanishing on a sequence with a prescribed limit law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Peak Peak.Curvature Peak.Exchange
open Source.Lattice (Window)
open Equator.Quiet.Profile.Insertion (Frame)
open Seam (Priced)
open scoped Topology

namespace Fixed

variable {f g : ℝ → ℝ} {C D x y a : ℝ}

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
    {s : Scene hν hS hp} {r : Rates} {γ : ℝ}

variable {t : ℕ → ℕ} {L R : ℕ → ℝ} {P : FieldLaw 2} {η : ℝ}

def sample (η : ℝ) (L R : ℕ → ℝ) (t : ℕ → ℕ) (i : ℕ) : Sample :=
  ⟨η,L i,R i,t i⟩

theorem depth (hL : Tendsto L atTop atTop)
    (hl : Tendsto (fun i => (t i:ℝ)-L i) atTop atTop)
    (hr : Tendsto (fun i => R i-(t i:ℝ)) atTop atTop) (η : ℝ) :
    Tendsto (fun i => (sample η L R t i).depth) atTop atTop := by
  refine tendsto_atTop.mpr fun N => ?_
  filter_upwards [hL.eventually_ge_atTop N,hl.eventually_ge_atTop N,
    hr.eventually_ge_atTop (N+1)] with i h₁ h₂ h₃
  simp only [sample,Sample.depth,Nat.cast_add,Nat.cast_one,le_min_iff]
  exact ⟨h₁,h₂,by linarith only [h₃]⟩

theorem small (hP : P ∈ s.F)
    (ht : Tendsto (fun i => (t i:ℝ)) atTop atTop)
    (hl : Tendsto (fun i => (t i:ℝ)-L i) atTop atTop)
    (hr : Tendsto (fun i => R i-(t i:ℝ)) atTop atTop)
    (hY : Tendsto (fun i => series ν S p (t i)) atTop (𝓝 P))
    (hη : 0 < η) :
    Tendsto (fun i => s.size (sample η L R t i)) atTop (𝓝 0) := by
  have he := tendsto_exponential hη s.signal.nonneg s.signal.bound
    (s.signal.shift s.shift t P hP (tendsto_natCast_atTop_iff.mp ht) hY)
  have hf := tendsto_exp_neg_atTop_nhds_zero.comp
    ((tendsto_rpow_atTop s.initial.A.power).comp ht)
  have hm : Tendsto (fun i => min ((t i:ℝ)-L i) (R i-(t i:ℝ))) atTop atTop :=
    tendsto_atTop.mpr fun b =>
      ((hl.eventually_ge_atTop b).and (hr.eventually_ge_atTop b)).mono fun _ h => le_min h.1 h.2
  have hb := tendsto_exp_neg_atTop_nhds_zero.comp (hm.const_mul_atTop hη)
  simpa only [Scene.size,sample,Peak.amplitude,sigma,Selection.Speed.error,boundary,neg_mul,
    Function.comp_def,zero_add] using he.add (hf.add hb)

theorem eventually_in {x : ℕ → ℝ} (hx : Tendsto x atTop atTop) (ha : 0 < a) :
    ∀ᶠ i in atTop, a ∈ Peak.Exchange.band (x i) := by
  have h₁ := (tendsto_exp_neg_atTop_nhds_zero.comp hx).eventually_le_const ha
  have h₂ := (tendsto_exp_atTop.comp hx).eventually_ge_atTop a
  exact h₁.and h₂

end Fixed

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
