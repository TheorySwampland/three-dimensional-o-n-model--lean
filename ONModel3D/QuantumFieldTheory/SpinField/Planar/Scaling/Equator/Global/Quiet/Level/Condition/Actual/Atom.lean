module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Actual.Affinity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Sample

/-! Summing affinities with a cylinder test and refining the angle
digits recovers the corresponding entry of the plane amplitude.
The reference entry uses the ordinary finite vacuum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Actual

open Filter MeasureTheory StatisticalMechanics UniqueCFT.Entropy
open Equator.Prior.Volume (Config Weight haar Near cell width measurable_cell integrable
  mem_layer slot_congr cube total data_real)
open Equator.Prior.Amplitude.Schmidt (sum_cells)
open Equator.Prior (flat)
open Equator.Plane (Bit block data layer sample)
open Equator.Plane.Bridge (hit measurable_hit Row)
open Equator.Loop.Time.Light (Index)
open Equator.Loop.Time.Light.Wave (full restrictBits)
open Amplitude (Mirror rate)
open scoped Topology ComplexInnerProductSpace

variable {n k : ℕ} {s : Finset Bit} (u v : Mirror n)

def blank (n : ℕ) : Mirror n := ⟨0,fun _ => by simp [Cut.extend]⟩

theorem blank_weight (n : ℕ) : (blank n).law.f = (cube n).f := by
  have hz (η : Pattern 2 (box n)) :
      Real.exp (Current.Twist.action _ 0 η) =
        weight NonGaussian.betaChi _ 0 η := by
    simp [Current.Twist.weight_action,StatisticalMechanics.LeeYang.projection]
  simp only [blank,Mirror.law,Turn.tilted,StatisticalMechanics.LeeYang.partition,hz,cube,total]

theorem blank_mass (z : Row (block k (layer n))) :
    mass (blank n) z = UniqueCFT.Entropy.weight (data (sample n)) z := by
  rw [mass_eq,Weight.dens,blank_weight]
  exact (data_real (S := flat (layer n)) (fun _ hx => (mem_layer.mp hx).1)
    (measurableSet_cylinder z) fun _ _ h => slot_congr (i := z) h).symm

def entry (x : Row s) (k : ℕ) : ℝ :=
  if hs : s ⊆ block k (layer n) then
    ∑ z : Row (block k (layer n)),
      if restrictBits hs z = x then √(mass u z) * √(mass v z) else 0
  else 0

theorem atom_inner (x : Row s) (i k : ℕ) :
    ⟪Equator.Loop.Time.Light.Plane.sampleAtom (i,n,k) x,
      full (data (Turn.ensemble u.law)) (block k (layer n))⟫ =
      (entry u (blank n) x k : ℂ) := by
  rw [Equator.Loop.Time.Light.Plane.sampleAtom,entry]
  by_cases hs : s ⊆ block k (layer n)
  · rw [dite_eq_left hs,dite_eq_left hs,PiLp.inner_apply,Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro z _
    rw [WithLp.ofLp_toLp]
    by_cases hz : restrictBits hs z = x
    · rw [ite_eq_left hz,ite_eq_left hz,RCLike.inner_apply,blank_mass]
      change (√(mass u z) : ℂ) * (starRingEnd ℂ) (√(UniqueCFT.Entropy.weight
        (data (sample n)) z) : ℂ) = _
      rw [Complex.conj_ofReal,Complex.ofReal_mul]
    rw [ite_eq_right hz,ite_eq_right hz,inner_zero_left,Complex.ofReal_zero]
  rw [dite_eq_right hs,dite_eq_right hs,inner_zero_left,Complex.ofReal_zero]

theorem entry_near (x : Row s) (hs : s ⊆ block k (layer n)) :
    Near (2*(rate u+rate v)*width k) (entry u v x k) (∫ σ in hit x, overlap u v σ ∂haar) := by
  let F := (hit x).indicator (overlap u v)
  have hc (z : Row (block k (layer n))) :
      Near (2*(rate u+rate v)*width k)
        (if restrictBits hs z = x then √(mass u z) * √(mass v z) else 0)
        (∫ σ in hit z, F σ ∂haar) := by
    have he : (∫ σ in hit z, F σ ∂haar) =
        ∫ σ in hit z, if restrictBits hs z = x then overlap u v σ else 0 ∂haar := by
      refine integral_congr_ae (ae_restrict_of_forall_mem (measurable_hit z) fun σ hσ => ?_)
      have h : σ ∈ hit x ↔ restrictBits hs z = x := by
        change restrictBits hs (cell k (layer n) σ) = x ↔ _
        rw [show cell k (layer n) σ = z from hσ]
      simp only [F,Set.indicator,h]
    rw [he]
    by_cases h : restrictBits hs z = x
    · simpa only [ite_eq_left h] using affinity u v z
    simp [h,Near]
  have hf : Integrable F haar := (integrable (continuous_overlap u v) haar).indicator (measurable_hit x)
  have he : (∑ z : Row (block k (layer n)), ∫ σ in hit z, F σ ∂haar) =
      ∫ σ in hit x, overlap u v σ ∂haar :=
    (sum_cells (measurable_cell k (layer n)) hf).trans (integral_indicator (measurable_hit x))
  rw [entry,dite_eq_left hs,← he,Near,Finset.mul_sum,Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun z _ => (hc z).1,Finset.sum_le_sum fun z _ => (hc z).2⟩

theorem entry_limit (x : Row s) (hs : ∀ᶠ k in atTop, s ⊆ block k (layer n)) :
    Tendsto (entry u v x) atTop (𝓝 (∫ σ in hit x, overlap u v σ ∂haar)) := by
  let e := fun k => 2*(rate u+rate v)*width k
  have h : Tendsto e atTop (𝓝 0) := by
    simpa only [e,width,mul_zero] using ((tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)).const_mul (2*Real.pi)).const_mul
        (2*(rate u+rate v))
  let b := ∫ σ in hit x, overlap u v σ ∂haar
  have h₁ := h.neg.rexp.mul_const b
  have h₂ := h.rexp.mul_const b
  rw [neg_zero,Real.exp_zero,one_mul] at h₁
  rw [Real.exp_zero,one_mul] at h₂
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ h₂ ?_ ?_
  · filter_upwards [hs] with k hk
    rw [Real.exp_neg,inv_mul_le_iff₀ (Real.exp_pos _)]
    exact (entry_near u v x hk).2
  exact hs.mono fun _ hk => (entry_near u v x hk).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Actual
end
