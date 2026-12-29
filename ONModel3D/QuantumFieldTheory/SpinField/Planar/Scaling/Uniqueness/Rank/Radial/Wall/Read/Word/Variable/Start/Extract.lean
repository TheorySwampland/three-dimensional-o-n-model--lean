module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Variable.Start.Enlarge

import Mathlib.Tactic.Linarith

/-! Extract a magnetic realization on the dyadic exterior mesh of
the fixed, permanently growing dipole. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Variable.Start

open Critical Filter
open NonGaussian (betaChi)
open Thermal.Bond (State width)
open Thermal.Bond.Single.Barrier.Compact.Variable (Active)
open Thermal.Bond.Single.History.Moment (DX)
open Equator.Rigid (Measured)
open scoped Topology

local notation "bounded" => Read.Word.Start.bounded

variable {ν : State} {S : LatticeFamily} {f : RealTest} {ρ : ℝ}

theorem extract (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (hw : Measured ν S f) (hρ : 11/4 < ρ) (hA : Advance ν hS f ρ) :
    ∃ (s : ℕ) (hs : 0 < s) (K : ℝ) (u r : ℕ → ℕ) (Q : FieldLaw 2), 8 ≤ s ∧ 0 < K ∧
      Realizes ν S f u Q ∧ (∀ i, s ≤ r i) ∧ Tendsto r atTop atTop ∧
      (∀ L : ℕ, ∀ᶠ i in atTop, L*r i ≤ u i) ∧
      Tendsto (fun i => (width 1 (u i))^ρ * DX ν (bounded ν hS f hs) (width 1 (u i))) atTop atTop ∧
      ∀ᶠ i in atTop, Active ν ρ K ((2:ℝ)^ρ) (r i) (u i) (bounded ν hS f hs) := by
  obtain ⟨_,_,h₀⟩ := exists_realization hν hS hf
  obtain ⟨s,hs,K,γ,h₈,hK,hγ,hcap,k,hpos,hG⟩ := fixed hν hS hf hw hρ hA h₀
  obtain ⟨n,r,hmono,hn,hr,hT,hm,hD,ha⟩ := enlarge hν hS (by linarith) hs h₈ hK hγ hcap hpos hG
  obtain ⟨a,Q,ha',hL,_,_⟩ := probe_extract hν hS hf (vanishing_reciprocal hmono hn)
  have h : Realizes ν S f (n ∘ a) Q := ⟨hmono.comp ha',fun i => hn (a i),hL⟩
  have hTa := ha'.tendsto_atTop
  exact ⟨s,hs,K,n ∘ a,r ∘ a,Q,h₈,hK,h,fun i => hr (a i),hT.comp hTa,
    fun L => hTa.eventually (hm L),hD.comp hTa,hTa.eventually ha⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Word.Variable.Start
end
