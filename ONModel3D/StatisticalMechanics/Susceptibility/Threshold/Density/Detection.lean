module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Density.Power
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Compact.Detection
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Regular
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Polynomial
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Pairing

/-! Transfer a nonzero exterior projection to a power of an actual lattice
field. The test is located beyond radius 1/8. It therefore survives the
Gibbs update inside radius 1/16 exactly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Density

open QuantumFieldTheory.SpinField Planar Planar.Scaling Thermal
open Critical Critical.Interaction Filter MeasureTheory
open NonGaussian (betaChi)
open Bond (State Observable Magnetic probe)
open Bond.Single (vector Outside)
open Bond.Single.Barrier.Compact (Weak from_strong)
open Bond.Single.Barrier.Compact.Variable (Active stage)
open Bond.Single.History.Moment (DX)
open Uniqueness.Rank.Radial.Wall.Read (reading strong_product weak_strong)
open StatisticalMechanics
open scoped Topology InnerProductSpace

variable {ν : State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    {u r : ℕ → ℕ} {l : Filter ℕ} {p : Ultrafilter ℕ} {X : ℕ → Observable}
    {ρ K M : ℝ} {g : SpinTest 2} {w : Magnetic Q}

def samplePower (ν : State) (hS : IsRawField S) (f : RealTest)
    (g : SpinTest 2) (k : ℕ) (a : Spacing) : Observable :=
  ⟨fun σ => ((probeUnit ν S f a).val • S a σ) g ^ k,
    ((continuous_eval_const g).pow k).comp ((lattice_scaled hS (probeUnit ν S f)).continuous a)⟩

theorem samplePower_apply (ν : State) (hS : IsRawField S) (f : RealTest)
    (g : SpinTest 2) (k : ℕ) (a : Spacing) (σ : SpinConfiguration 2) :
    samplePower ν hS f g k a σ = ((probeUnit ν S f a).val • S a σ) g ^ k := rfl

theorem power_pair (hS : IsRawField S) (h : Uniqueness.Realizes ν S f u Q)
    (hk : l ≤ atTop) (hw : Weak hS f h.pos l (fun i => vector ν (X i)) w)
    (hb : ∀ᶠ i in l, ‖vector ν (X i)‖ ≤ K) (hQ : Collision.HasProducts Q)
    (g : SpinTest 2) (k : ℕ) :
    Tendsto (fun i => ⟪vector ν (X i),
      vector ν (samplePower ν hS f g k (reciprocal (u i) (h.pos i)))⟫_ℝ) l
      (𝓝 ⟪w,power hQ g k⟫_ℝ) := by
  have he : ⇑(power hQ g k) =ᵐ[Q.toMeasure] fun ω => ω g ^ k :=
    (Stress.Shear.Net.Law.memLp_power hQ g k).coeFn_toLp
  exact weak_strong hw (from_strong hk (strong_product hS h
    ((continuous_eval_const g).pow k) he (fun _ : Fin k => g) 1
    (fun _ => by simp))) hb

theorem detect (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : Uniqueness.Realizes ν S f u Q) (hk : l ≤ atTop)
    (hw : Weak hS f h.pos l (fun i => vector ν (X i)) w)
    (hb : ∀ᶠ i in l, ‖vector ν (X i)‖ ≤ K)
    (hy : ∃ Y : Bond.Test, Outside (3/16) Y ∧ 0 < ⟪w,probe Q Y⟫_ℝ) :
    ∃ (g : SpinTest 2) (k : ℕ) (c : ℝ), Outer (1/8) g ∧ c ≠ 0 ∧
      Tendsto (fun i => ⟪vector ν (X i),
        vector ν (samplePower ν hS f g k (reciprocal (u i) (h.pos i)))⟫_ℝ) l (𝓝 c) := by
  have hQ := FirstZero.RegularLaw.of_limit
    (fun i => FirstZero.law_regular hν hS (probeUnit ν S f) (reciprocal (u i) (h.pos i))) h.limit
  obtain ⟨Y,hY,hY'⟩ := hy
  obtain ⟨g,k,hg,hg'⟩ := exists_power hQ (by norm_num : (0:ℝ) < 3/16)
    (by norm_num : (1:ℝ)/8 < 3/16) hY hY'.ne'
  exact ⟨g,k,_,hg,hg',power_pair hS h hk hw hb hQ.products g k⟩

variable {n : ℕ}

private theorem sample_exterior (ν : State) (hS : IsRawField S) (f : RealTest)
    (hg : Outer (1/8) g) (k : ℕ) (hn : 0 < n)
    (σ : SpinConfiguration 2) (η : Pattern 2 (Bond.ball ((n:ℝ)/16))) :
    samplePower ν hS f g k (reciprocal n hn) (fillRegion (Bond.ball ((n:ℝ)/16)) σ η) =
      samplePower ν hS f g k (reciprocal n hn) σ := by
  simp only [samplePower_apply]
  apply congrArg (fun x : ℝ => x ^ k)
  have hs := ((lattice_scaled hS (probeUnit ν S f)) (reciprocal n hn)).2
  refine ((hs (fillRegion _ σ η) g).congr_fun ?_).unique (hs σ g)
  intro x
  by_cases hx : x ∈ Bond.ball ((n:ℝ)/16)
  · have hh : radius (fun j => (reciprocal n hn).val * (x j : ℝ)) ≤ 1/8 := by
      rw [Bond.radius_sample,div_le_iff₀ (Nat.cast_pos.mpr hn)]
      linarith only [Bond.mem_ball.mp hx,Nat.cast_nonneg (α := ℝ) n]
    rw [hg.2 _ hh,inner_zero_left,inner_zero_left]
  simp only [fillRegion,dite_eq_right hx]

theorem stage_pair (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (f : RealTest) (hg : Outer (1/8) g) (k : ℕ) (hn : 0 < n) (Z : Observable) :
    ⟪vector ν (stage ν n Z),vector ν (samplePower ν hS f g k (reciprocal n hn))⟫_ℝ =
    (∫ σ, Z σ * samplePower ν hS f g k (reciprocal n hn) σ ∂ν.toMeasure) /
      DX ν Z (Bond.width 1 n) := by
  rw [Bond.exterior_pair hν _ _ _ (sample_exterior ν hS f hg k hn),
    real_inner_comm,vector,vector,ContinuousMap.inner_toLp]
  simp only [starRingEnd_apply,star_trivial,stage,ContinuousMap.coe_mk,div_mul_eq_mul_div,
    integral_div]

theorem detect_record (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (h : Uniqueness.Realizes ν S f u Q) (hk : (p : Filter ℕ) ≤ atTop)
    (hρ : 0 < ρ) (hr : ρ < 3) (hK : 0 < K) (hM : 0 < M)
    (ht : Tendsto r (p : Filter ℕ) atTop)
    (hm : ∀ L : ℕ, ∀ᶠ i in p, L*r i ≤ u i)
    (ha : ∀ᶠ i in p, Active ν ρ K M (r i) (u i) (X i)) :
    ∃ (g : SpinTest 2) (k : ℕ) (c : ℝ), Outer (1/8) g ∧ c ≠ 0 ∧
      Tendsto (fun i =>
        (∫ σ, X i σ * samplePower ν hS f g k (reciprocal (u i) (h.pos i)) σ ∂ν.toMeasure) /
          DX ν (X i) (Bond.width 1 (u i))) (p : Filter ℕ) (𝓝 c) := by
  obtain ⟨⟨_,_,hb⟩,w,hw,hY⟩ := Compact.detect_stage hν hS hf h hk hρ hr hK hM ht hm ha
  obtain ⟨g,k,c,hg,hc,hd⟩ := detect hν hS h hk hw hb hY
  exact ⟨g,k,c,hg,hc,hd.congr fun i => stage_pair hν hS f hg k (h.pos i) _⟩

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Density
end
