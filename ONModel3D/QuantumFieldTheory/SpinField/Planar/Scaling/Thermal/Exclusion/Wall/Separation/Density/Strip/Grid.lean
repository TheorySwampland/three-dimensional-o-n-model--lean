module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Strip.Reflection
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Strip.Partition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Strip.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Moment.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.OuterTail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Paid
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Density.Paid
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify.Window

/-! A smooth window in one exterior half-space has its whole finite
lattice reading on a single reflection cap. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Strip

open Filter MeasureTheory Critical QFTInfra.Foundation Uniqueness
open NonGaussian (betaChi)
open Stress.Fixed (IsBoundedObservable)
open Stress.Fixed.Shell.Slide (upper lower)
open Separation.Window (mesh normalized)
open Recovery (location)
open Current.Lattice.Identify (location_finite sampled_above)
open Bridge.Outward (rescale)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {u : ℕ → ℕ} {Q : FieldLaw 2} {h : Realizes ν S p u Q}
    {ι : Type} {l : Filter ι} {j : ι → ℕ} {d : ℕ} {c : ℝ}

def sample (h : Realizes ν S p u Q) (c : ℝ) (m : ℕ) (σ : SpinConfiguration 2) : Field 2 :=
  c • normalized h m σ

theorem sample_continuous (hS : IsRawField S) (m : ℕ) :
    Continuous (sample h c m) :=
  (Annulus.continuous_normalized h hS m).const_smul c

theorem power_limit (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hj : Tendsto j l atTop) (f : SpinTest 2) (n : ℕ) :
    Tendsto (fun i => energy vacuum (fun σ => sample h c (j i) σ f) n) l
      (𝓝 (energy (rescale Q c).toMeasure (fun ω => ω f) n)) := by
  have hm : Continuous (fun ω : Field 2 => c • ω) := by fun_prop
  rw [energy,rescale,ProbabilityMeasure.toMeasure_map,
    integral_map (f := fun ω : Field 2 => ω f ^ (2*n)) hm.measurable.aemeasurable
      (((continuous_eval_const f).pow (2*n)).aestronglyMeasurable)]
  have ht := ((Annulus.vacuum_power h hν hS f (2*n)).comp hj).const_mul (c^(2*n))
  simpa only [energy,Taylor.moment,Annulus.value,sample,smul_apply,smul_eq_mul,
    mul_pow,integral_const_mul,Function.comp_apply] using ht

private theorem half_grid (N : ℕ) (hN : 0 < N) (v : Face) (z : Site)
    (hz : location (reciprocal N hN) z ∈ half d v) :
    2 * ((N/d:ℕ):ℤ) ≤ (if v.2 then z v.1 else -z v.1) := by
  let q : ℤ := if v.2 then z v.1 else -z v.1
  have hh : 2 < (d:ℝ) * ((N:ℝ)⁻¹ * (q:ℝ)) := by
    rcases v with ⟨i,b⟩
    cases b <;> simpa [half,location,reciprocal,q,mul_neg] using hz
  have hN' : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
  have hd : (d:ℝ) * ((N/d:ℕ):ℝ) ≤ (N:ℝ) := by exact_mod_cast Nat.mul_div_le N d
  have hq : 2*(N:ℝ) < (d:ℝ)*(q:ℝ) := by
    rw [show (d:ℝ) * ((N:ℝ)⁻¹ * (q:ℝ)) = ((d:ℝ)*(q:ℝ))/(N:ℝ) by ring] at hh
    exact (lt_div_iff₀ hN').mp hh
  have hq' : (d:ℝ)*(2*((N/d:ℕ):ℝ)) < (d:ℝ)*(q:ℝ) := by
    exact (show (d:ℝ)*(2*((N/d:ℕ):ℝ)) ≤ 2*(N:ℝ) by linarith only [hd]).trans_lt hq
  have hf := (lt_of_mul_lt_mul_left hq' (Nat.cast_nonneg d)).le
  change 2*((N/d:ℕ):ℤ) ≤ q
  apply (Int.cast_le (R := ℝ)).mp
  push_cast
  exact hf

private theorem grid_cap {r b s t m : ℕ} {x y : Site} {f : RealTest} {w : Face}
    (hf : HasCompactSupport ⇑f) (hs : tsupport ⇑f ⊆ half d w)
    (hfit : Shell.Fits (u m/d) r b x y) (hb : |(s:ℤ)-t| ≤ b) (k : Fin 3) :
    Cap r (Pi.single k ((s:ℤ)-t) + x) y (location_finite hf (mesh h m)).toFinset := by
  have h₁ := Shell.fits_shift hfit hb k
  have h₂ (j : Fin 3) := (hfit j).2
  have hG (z : Site) (hz : z ∈ (location_finite hf (mesh h m)).toFinset) :=
    half_grid (u m) (h.pos m) w z (hs ((location_finite hf (mesh h m)).mem_toFinset.mp hz))
  rcases w with ⟨i,b'⟩
  cases b'
  · refine ⟨i,-(2*((u m/d:ℕ):ℤ)),.inr ⟨?_,?_,?_⟩⟩
    · have := neg_le_abs (((Pi.single k ((s:ℤ)-t) : Site) + x) i)
      have := h₁ i
      omega
    · have := neg_le_abs (y i)
      have := h₂ i
      omega
    · intro z hz
      change z i ≤ _
      have hp := hG z hz
      change 2*((u m/d:ℕ):ℤ) ≤ -z i at hp
      omega
  · refine ⟨i,2*((u m/d:ℕ):ℤ),.inl ⟨?_,?_,?_⟩⟩
    · have := le_abs_self (((Pi.single k ((s:ℤ)-t) : Site) + x) i)
      have := h₁ i
      omega
    · have := le_abs_self (y i)
      have := h₂ i
      omega
    · exact hG

theorem half_power {r b s t m : ℕ} {x y : Site} {a e : ℤ} {B C : ℝ} {P : Pair}
    {i k : Fin 3} {q : Fin 2} {f : RealTest} {v : Face}
    (hS : IsRawField S) (hl : Loaded i a e x y r B P) (hik : i ≠ k)
    (ha : a ≤ e) (hr : 0 < r) (hp : Price 2 r B C) (hC : 0 ≤ C)
    (hh : Shell.Fits (u m/d) r b x y) (hb : |(s:ℤ)-t| ≤ b)
    (hf : HasCompactSupport ⇑f) (hs : tsupport ⇑f ⊆ half d v) (n : ℕ) :
    energy (tilt (cluster k P s t)) (fun σ => sample h c m σ (componentTest q f)) n ≤
      Real.sqrt (C * energy vacuum (fun σ => sample h c m σ (componentTest q f)) (2*n)) := by
  have hd := grid_cap (h := h) hf hs hh hb k
  have hX : DependsOn (fun σ => sample h c m σ (componentTest q f) ^ (2*n))
      ((location_finite hf (mesh h m)).toFinset : Set Site) := by
    have hdep := sampled_above hS (probeUnit ν S p) (mesh h m) q hf
    intro σ τ he
    exact congrArg (fun R : ℝ => (c * R)^(2*n))
      (hdep (fun z hz => he z ((location_finite hf (mesh h m)).mem_toFinset.mpr hz)))
  have hBd : IsBoundedObservable (fun σ => sample h c m σ (componentTest q f) ^ (2*n)) :=
    .of_continuous (((continuous_eval_const _).comp (sample_continuous hS m)).pow _)
  have hsep : ((Pi.single k ((s:ℤ)-t) : Site) + x) i + 16*r < y i := by
    rw [Pi.add_apply,Pi.single_eq_of_ne hik,zero_add]
    have := hl.below
    have := hl.above
    omega
  apply power_le (bounded_cluster ..).1 (cluster_nonneg k P s t)
  rw [cluster,← Pi.single_sub]
  exact hd.square (hl.low.offset _) hl.high hp hC hsep hBd hX

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Density.Retreat.Strip
end
