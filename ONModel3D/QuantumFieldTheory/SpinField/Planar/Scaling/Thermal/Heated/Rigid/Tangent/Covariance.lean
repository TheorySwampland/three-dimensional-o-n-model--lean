module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Tangent.Series
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.PairBound
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Insertion.Table

/-! The two-bond covariance in a compact table returns to the
critical covariance at every mesoscopic separation. The joint
cumulant and the three quotients can move independently. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Tangent

open Critical Filter MeasureTheory PowerSeries
open StatisticalMechanics.PhaseDiagram (LatticeBond)
open Dose (value term table)
open Dose.Forest (thermal series gain)
open Insertion (Base dressed pinnedSeries joined pair_covariance)
open Exterior.Forest (Spaced)
open scoped Topology

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {hS : IsRawField S}
    {u : ℕ → ℕ} {s : ℕ → ℝ} {M : ℕ} {δ : ℝ} {z : ℕ → Fin 2 → LatticeBond}

def pairTable (ν : Collision.State) (M R : ℕ) (t : ℝ) (z : Fin 2 → LatticeBond) :=
  let τ := (table ν (Unit.T ν) M R t).toMeasure
  let θ := fun i => thermal ν (Unit.T ν) M R (z i)
  (∫ σ, θ 0 σ * θ 1 σ ∂τ) - (∫ σ, θ 0 σ ∂τ) * ∫ σ, θ 1 σ ∂τ

theorem pair_series (b : Base ν S hS p) (hu : Tendsto u atTop atTop)
    (hs : Tendsto s atTop (𝓝[≥] 0)) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hz : ∀ᶠ i in atTop, Spaced (u i) δ (z i)) (M : ℕ) :
    Tendsto (fun i => pairTable ν M (u i) (s i) (z i) -
      pairTable ν M (u i) 0 (z i)) atTop (𝓝 0) := by
  obtain ⟨_,_,hC,hf⟩ := b.flow
  have hh := Insertion.bonds_bound (d := δ) b.free b.nonzero b.recovers hC hf M
  obtain ⟨B₀,hB₀,h₀⟩ := hh 0 hδ hδ'
  obtain ⟨B₁,hB₁,h₁⟩ := hh 1 hδ hδ'
  obtain ⟨B₂,hB₂,h₂⟩ := hh 2 hδ hδ'
  obtain ⟨B₃,hB₃,h₃⟩ := Insertion.joined_bound b.free b.nonzero b.recovers hC hf M hδ hδ'
  let T := Unit.T ν
  let D i := dressed ν T M (u i) 12 1
  let P i := pinnedSeries ν T M (u i) 12 (z i) 1
  let A (j : Fin 2) i := pinnedSeries ν T M (u i) 12 (fun _ : Fin 1 => z i j) 1
  let V i := series M (u i) (joined ν T M (u i) 12 (z i) Finset.univ)
  have hc : 0 < gain (11/4) 12 := by norm_num [gain]
  obtain ⟨s₀,d₀⟩ := series_change (P := D) hs hB₀ hc (by
    filter_upwards [hu.eventually h₀,hu.eventually (eventually_gt_atTop 0)] with i hi hi'
    let e : Fin 0 → LatticeBond := fun j => Fin.elim0 j
    have he := hi e ⟨fun j => Fin.elim0 j,fun j => Fin.elim0 j⟩
    rw [Insertion.pinnedSeries_none hi' _ (F := 1) continuous_const] at he
    exact he)
  have hA (j : Fin 2) := series_change (P := A j) hs hB₁ hc (by
    filter_upwards [hu.eventually h₁,hz] with i hi hi'
    exact hi _ ⟨fun _ => hi'.1 j,fun a b hab => (hab (Subsingleton.elim _ _)).elim⟩)
  obtain ⟨s₂,d₂⟩ := series_change (P := P) hs hB₂ hc (by
    filter_upwards [hu.eventually h₂,hz] with i hi hi' using hi _ hi')
  obtain ⟨s₃,d₃⟩ := series_change (P := V) hs hB₃ hc (by
    filter_upwards [hu.eventually h₃,hz] with i hi hi' using hi _ hi')
  have hd (i) : value (D i) 0 = 1 := (term_zero _).2.trans Insertion.dressed_constant
  have hl : Tendsto (fun i => value (D i) (s i)) atTop (𝓝 1) := by
    have hh := d₀.small.add_const 1
    simp only [hd,sub_add_cancel,zero_add] at hh
    exact hh
  have hq := ((d₂.divisor hl).small.sub (((hA 0).2.divisor hl).product
    ((hA 1).2.divisor hl))).add d₃.small
  rw [sub_zero,add_zero] at hq
  refine hq.congr' ?_
  filter_upwards [hu.eventually (eventually_gt_atTop 0),s₀,s₂,s₃,
    eventually_all.mpr (fun j => (hA j).1),hl.eventually_ne one_ne_zero] with i hi i₀ i₂ i₃ i₁ hd'
  have ht := pair_covariance hi (z i) i₀ hd' i₁ i₂ i₃
  have h0 := pair_covariance (ν := ν) (T := T) (M := M) (K := 12) hi (z i)
    (term_zero _).1 (by rw [hd]; exact one_ne_zero) (fun _ => (term_zero _).1)
    (term_zero _).1 (term_zero _).1
  unfold pairTable
  rw [ht,h0]
  simp only [D,P,A,V,T] at hd ⊢
  rw [hd,div_one,div_one,div_one]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Tangent
end
