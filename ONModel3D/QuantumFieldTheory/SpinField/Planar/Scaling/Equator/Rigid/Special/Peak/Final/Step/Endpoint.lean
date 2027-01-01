module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Step.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Combine
import Mathlib.Tactic.Linarith

/-! Produce a chart from endpoint estimates. The extra
band width is used to price the next endpoint on the current band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Peak Peak.Curvature Peak.Exchange
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}

namespace Scene

variable {s : Scene hν hS hp} {z : Sample} {r : Rates} {δ C₀ γ : ℝ}
    {f : ℝ → ℝ → ℕ → ℝ → ℝ}

structure Endpoint (C x : ℝ) (g : ℝ → ℝ) : Prop where
  deep : 4 ≤ exp x
  bounded : Controlled C (2*x) g
  continuous : ContinuousOn g (Peak.Exchange.band (2*x))

theorem Endpoint.reduce {C x : ℝ} {g : ℝ → ℝ} (h : Endpoint C x g) :
    Controlled C x g ∧ ContinuousOn g (Peak.Exchange.band x) := by
  have hx : 0 ≤ x := one_le_exp_iff.mp (by linarith only [h.deep])
  have he : x ≤ 2*x := by linarith only [hx]
  exact ⟨Equator.Quiet.Profile.controlled_shrink h.bounded he (by linarith only [h.deep]),
    h.continuous.mono (Peak.Exchange.band_mono he)⟩

def Fixed (s : Scene hν hS hp) (f : ℝ → ℝ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (t : ℕ → ℕ) (L R : ℕ → ℝ) (P : FieldLaw 2), P ∈ s.F →
    Tendsto L atTop atTop → (∀ᶠ i in atTop, ∀ u ∈ Icc (L i) (R i), series ν S p u ∈ s.O) →
    Tendsto (fun i => (t i:ℝ)-L i) atTop atTop → Tendsto (fun i => R i-(t i:ℝ)) atTop atTop →
    Tendsto (fun i => series ν S p (t i)) atTop (𝓝 P) → ∀ a > 0,
      Tendsto (fun i => f (L i) (R i) (t i) a) atTop (𝓝 (s.initial.A.sphere P a))

def Covered (s : Scene hν hS hp) (γ C : ℝ) (f : ℝ → ℝ → ℕ → ℝ → ℝ) :=
  s.Late fun z => Endpoint C (γ*s.depth z.L z.R z.j) (f z.L z.R z.j)

theorem chart {C : ℝ} (hγ : 0 < γ) (hf : s.Fixed f) (hc : s.Covered γ C f) :
    ∃ A : s.Chart, A.β = s.initial.A.β ∧ A.γ = γ ∧ A.profile = f := by
  obtain ⟨N,η,hη,he⟩ := hc
  refine ⟨⟨s.initial.A.β,γ,max N 0,N+1,C,f,s.initial.A.sphere,s.initial.A.power,
    hγ,?_,hf,s.initial.A.finite⟩,rfl,rfl,rfl⟩
  intro L R hL hO j hl hr
  let z : Sample := ⟨min η 1,L,R,j⟩
  have hz : s.Valid z := ⟨⟨lt_min hη one_pos,min_le_right ..⟩,(le_max_right ..).trans hL,hO⟩
  have hd : N ≤ z.depth := by
    simp only [z,Sample.depth,le_min_iff,Nat.cast_add,Nat.cast_one]
    exact ⟨(le_max_left ..).trans hL,by linarith only [hl],by linarith only [hr]⟩
  exact (he z hz hd (min_le_left ..)).reduce.1

theorem close_to_start (hf : ∀ (t : ℕ → ℕ) (L R : ℕ → ℝ) (P : FieldLaw 2), P ∈ s.F →
    Tendsto L atTop atTop → (∀ᶠ i in atTop, ∀ u ∈ Icc (L i) (R i), series ν S p u ∈ s.O) →
    Tendsto (fun i => (t i:ℝ)-L i) atTop atTop → Tendsto (fun i => R i-(t i:ℝ)) atTop atTop →
    Tendsto (fun i => series ν S p (t i)) atTop (𝓝 P) → ∀ a > 0,
      Tendsto (fun i => f (L i) (R i) (t i) a -
        s.initial.A.profile (L i) (R i) (t i) a) atTop (𝓝 0)) : s.Fixed f := by
  intro t L R P hP hL hO hl hr hY a ha
  have h := s.initial.A.pointwise t L R P hP hL
    (hO.mono fun _ h u hu => (h u hu).1) hl hr hY a ha
  simpa only [sub_add_cancel,zero_add] using
    (hf t L R P hP hL hO hl hr hY a ha).add h

end Scene

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
