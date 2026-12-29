module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Compact.Prediction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Compact.Truncate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.History.Moment

/-! A subvolume record gives a nonzero exterior magnetic vector with the
full lattice norm. It is realized strongly through bounded field tests on
every ultrafilter refining the given record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Compact

open Critical Critical.Interaction Filter MeasureTheory
open NonGaussian (betaChi)
open Stress.Fixed
open scoped InnerProductSpace Topology BoundedContinuousFunction

variable {ν : Bond.State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    {hS : IsRawField S} {u : ℕ → ℕ} {hu : ∀ i, 0 < u i}
    {l : Filter ℕ} {X : ℕ → Bond.Observable} {w : Magnetic Q} {r B d : ℝ}

open StatisticalMechanics
open NonGaussian.Pairing (integrableWords_of_limit)

def Retained (ν : Bond.State) (ρ K : ℝ) (n : ℕ) : Prop :=
  let R := width 1 n
  1 ≤ K * R^ρ * D ν R ∧
  ∀ t : ℝ, 1 ≤ t → t ≤ R → t^ρ * D ν t ≤ K * R^ρ * D ν R

theorem shell_direction (ν : Bond.State) (n : ℕ) :
    predicted ν (width 1 n) (shell ν n) = direction ν (width 1 n) 0 := by
  let F : Bond.Observable := ⟨_,continuous_resample betaChi (ball ((n:ℝ)/16)) (Unit.U ν 0)⟩
  have he : shell ν n = (D ν (width 1 n))⁻¹ • F := by
    apply ContinuousMap.ext
    intro σ
    exact (div_eq_inv_mul _ _)
  have h₁ : (n:ℝ)/16 ≤ width 1 n := by
    unfold width
    linarith only [Nat.cast_nonneg (α := ℝ) n]
  rw [he,predicted_smul,show predicted ν (width 1 n) F =
    predicted ν (width 1 n) (Unit.U ν 0) from nested h₁ _,predicted_heat,direction]

variable {p : Ultrafilter ℕ} {Δ ρ K : ℝ}

theorem record (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (ht : Tendsto u atTop atTop)
    (hl : Tendsto (fun i => law ν S (probeUnit ν S f) (reciprocal (u i) (hu i))) atTop (𝓝 Q))
    (hk : (p : Filter ℕ) ≤ atTop) (hs : Scales Q Δ)
    (hρ : 0 < ρ) (hr : ρ < 3) (hK : 0 < K)
    (hm : ∀ᶠ i in p, Retained ν ρ K (u i)) :
    ∃ v : Magnetic Q, v ∈ Outer.space Q (1/4) ∧ ‖v‖ = 1 ∧ StrongOn hS f hu p
      (fun i => direction ν (width 1 (u i)) 0) v := by
  obtain ⟨C,_,hc⟩ := History.Moment.fourth hν hρ hr hK
  have ht' := ht.mono_left hk
  have hcut := truncate (ν := ν) (C := C) ht' ((hm.and (ht'.eventually hc)).mono
    fun _ hi => hi.2 hi.1.1 hi.1.2)
  obtain ⟨v,hv,hv'⟩ := compact hν hS hf ht hl hk hs hcut
  simp only [shell_direction] at hv'
  have hn := hv'.norm hl hk
  simp only [norm_direction hν] at hn
  exact ⟨v,hv,tendsto_nhds_unique hn tendsto_const_nhds,hv'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Compact
end
