module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Shield.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Shield.Reach

/-! On a visit to a compact family of primary laws, a prescribed field
above a fixed floor gives any requested power of distance in the signed
covariance and the response to a remote increase of that field. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Shield

open Critical NonGaussian MeasureTheory StatisticalMechanics Filter Set
open Stress.Fixed.Construction.Response (mesh)
open Stress.Fixed.Gap
open Rigid.Special (primaryLaws)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {F : Set (FieldLaw 2)}

theorem screen (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hF : F ⊆ primaryLaws ν S p) (hc : IsCompact F) (m : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∃ O : Set (FieldLaw 2), IsOpen O ∧ F ⊆ O ∧ ∃ N₀ : ℕ, ∀ q : ℕ, 2 ≤ q →
      ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 1024^2*q ≤ d → ∀ N ≥ N₀,
        (∀ L, q*N ≤ L → L ≤ d*N → law ν S (probeUnit ν S p) (mesh L) ∈ O) →
        ∀ δ : ℝ, K * (Report.unit ν N)⁻¹ ≤ q * δ →
        ∀ a : Site → ℝ, 0 ≤ a → (∀ x ∈ box (d*N) \ box (2*(q*N)), δ ≤ a x) →
        ∀ᶠ Ω : Finset Site in atTop, Screened Ω a (q*N) (d*N) (C / (d:ℝ)^m) := by
  obtain ⟨k,hk,hpow⟩ := power m
  obtain ⟨K,hK,O,ho,hF₀,N₀,h⟩ := uniform hν hS hp hF hc hk
  refine ⟨K,hK,O,ho,hF₀,max 8 N₀,fun q hq => ?_⟩
  obtain ⟨C,hC,hc⟩ := hpow q hq
  refine ⟨C,hC,fun d hd N hN hO δ hδ a ha hl => ?_⟩
  obtain ⟨n,hn,hb⟩ := hc d hd
  have hr := radius_mul hn N
  have hq₀ : 0 < q := by omega
  have hle : N ≤ q*N := Nat.le_mul_of_pos_left _ hq₀
  have hs : ∀ᶠ Ω : Finset Site in atTop, Stack Ω a k (q*N) (n+1) := by
    refine stack hν (by omega) hq₀ hK hδ (fun L hu hv => ?_) ha (fun x hx => hl x ?_)
    · exact h L (by omega) (hO L hu (by omega))
    · exact Finset.sdiff_subset_sdiff (Critical.Cut.box_subset hr) (Finset.Subset.refl _) hx
  filter_upwards [hs,eventually_ge_atTop ({0} : Finset Site)] with Ω hs h₀
  exact hs.reach ⟨0,h₀ (Finset.mem_singleton_self _)⟩ (by omega) ha hk hr hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Shield
