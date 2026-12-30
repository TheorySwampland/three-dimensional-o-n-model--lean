module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Mesh.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Strong.Source.Trim
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Probe.Box.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Probe.Mesh

/-! A bound independent of the truncation radius for the free
transverse variance of a unit step below the spherical density. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Close

open Critical Filter MeasureTheory StatisticalMechanics Set
open NonGaussian (betaChi)
open Critical.Interaction (radius)
open QFTInfra.Foundation (Point)
open Collision (UnitFn Window)
open Strong (trimmed trimmed_compact trim_smooth trim_nonneg trim_le)
open Sphere.Probe (transverse_at_zero transverse_mesh)
open Sphere.Probe.Box (weights pair pair_limit pair_eq)
open scoped Topology

def cover (Δ : ℝ) (n : ℕ) : RealTest :=
  (trimmed_compact (Sphere.weight (3-Δ)) n).toSchwartzMap
    ((Sphere.smooth_weight _).mul (trim_smooth n))

theorem cover_apply (Δ : ℝ) (n : ℕ) (x : Point 2) :
    cover Δ n x = trimmed n (Sphere.weight (3-Δ)) x := rfl

theorem cover_window (Δ : ℝ) (n : ℕ) : Window (cover Δ n) :=
  ⟨trimmed_compact _ _,fun x => mul_nonneg (Sphere.weight_pos _ _).le (trim_nonneg n x)⟩

theorem cover_bound (Δ : ℝ) (n : ℕ) (x : Point 2) :
    |cover Δ n x| ≤ Sphere.weight (3-Δ) x := by
  rw [abs_of_nonneg ((cover_window Δ n).2 x),cover_apply,trimmed]
  exact mul_le_of_le_one_right (Sphere.weight_pos _ _).le (trim_le _ _)

theorem cover_sample (z : UnitFn) (a : Spacing) (Δ : ℝ) (m n : ℕ) :
    Mesh.sample z a (cover Δ m) n = weights z a (box n) (cover Δ m) := by
  funext i
  have h : radius (Mesh.location a i.val) = radius (fun k => a.val * (i.val k : ℝ)) := by
    rw [radius,radius]
    refine congrArg Real.sqrt (Finset.sum_congr rfl fun k _ => ?_)
    rw [Mesh.location_apply,mul_pow,mul_pow]
    split <;> simp
  rw [Mesh.sample_apply,weights,samplePoint_inverseMesh,cover_apply,cover_apply,trimmed,trimmed,
    Sphere.weight,Sphere.weight,Strong.trim,Strong.trim,h,mul_comm _ (Mesh.dose z a)]
  rfl

theorem pair_le {Λ : Finset Site} {b f : ↥Λ → ℝ} (hb : 0 ≤ b) (hf : b ≤ f) :
    pair 0 b b ≤ pair 0 f f := by
  rw [pair_eq,pair_eq]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_right (mul_le_mul (hf i) (hf j) (hb j) ((hb i).trans (hf i)))
      (Current.Twist.transverse_nonneg _ _ _)

def variance (Δ : ℝ) := energy Δ (Sphere.weight (3-Δ)) + 1

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Q : FieldLaw 2}
    {S : LatticeFamily} {z : UnitFn} {a : ℕ → Spacing} {Δ : ℝ}

theorem variance_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hl : HasFieldLimit atTop (fun j => law ν S z (a j)) Q)
    (hu : Stress.UnitCovariance Q Δ) (hd : Δ ∈ Ioo (0:ℝ) (3/2)) (m : ℕ) :
    ∀ᶠ j in atTop, ∀ᶠ n in atTop, ∀ b : ↥(box n) → ℝ, 0 ≤ b →
      b ≤ Mesh.sample z (a j) (cover Δ m) n → pair 0 b b ≤ variance Δ := by
  have h₀ : Window 0 := ⟨HasCompactSupport.zero,fun _ => le_rfl⟩
  have hf := cover_window Δ m
  have hm := transverse_mesh hl (fun j => FirstZero.law_regular hν hS z (a j)) h₀ hf hf
  have ht : Sphere.Probe.transverse Q 0 (cover Δ m) (cover Δ m) < variance Δ := by
    rw [transverse_at_zero hu]
    have he := dominated_integrable hd (Sphere.smooth_weight (3-Δ)).continuous.measurable
      (A := 1) (fun x => by rw [one_mul,abs_of_pos (Sphere.weight_pos _ _)])
    exact (energy_mono (cover_bound Δ m) he).trans_lt (lt_add_one _)
  have hbox : Tendsto box atTop atTop := tendsto_atTop.mpr eventually_subset_box
  filter_upwards [hm.eventually_lt_const ht] with j hj
  have hp := (Sphere.Probe.Box.pair_limit hν hS z (a j) h₀ hf hf).comp hbox
  filter_upwards [hp.eventually_lt_const hj] with n hn b hb hf'
  rw [cover_sample] at hf'
  have hz : weights z (a j) (box n) 0 = 0 := by ext; simp [weights]
  exact (pair_le hb hf').trans (hz ▸ hn.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Close
end
