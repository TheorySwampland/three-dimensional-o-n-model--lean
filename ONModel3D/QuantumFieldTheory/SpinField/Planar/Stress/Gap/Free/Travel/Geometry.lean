module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Cluster.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Reading.Limit
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Separation.Power

/-!
# The shrinking group and the two exterior points

Choose a fixed center at radius three in chart coordinates. Its physical
preimage avoids both sources. The group around that preimage has diameter
bounded by a constant times the chart scale, with a uniform multiple of
that same scale available at each spin.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Reading

open Filter MeasureTheory
open Critical NonGaussian Scaling QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_vanishing)
open Tier (Space basis)
open scoped Topology InnerProductSpace ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {n : ℕ → ℕ} {m k : ℕ} {ι E : Type} {ρ : E → ι} {σ : Fin 2 → ι}
    {Y : ι → PointSource n} {H : PointSource.Collection ι} {l : Fin m → Fin 2}
    {x y : E} {a : Fin m → Space} {Δ : ℝ}
    {S : LatticeFamily} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2}

namespace Cluster

open Motion

local notation "p₀" => basis 2

def base : Space := (3:ℝ) • p₀

theorem base_norm : ‖base‖ = 3 := by
  norm_num [base,norm_smul,Tier.basis_unit]

def group (a : Fin m → Space) (s : ℝ) (i : Fin m) : Space := base + s • a i

def innerWord (a : Fin m → Space) (s : ℝ) : Config 2 m :=
  WithLp.ofLp ∘ (fromChart p₀ ∘ group a s)

def outside : Config 2 2 := ![0,PointSource.image (1/2)]

def center : Point 2 := (fromChart p₀ base).ofLp

theorem base_range : 2 ≤ ‖base‖ ∧ ‖base‖ ≤ 4 := by
  rw [base_norm]
  norm_num

theorem group_range (a : Fin m → Space) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ i, 2 ≤ ‖group a s i‖ ∧ ‖group a s i‖ ≤ 4 := by
  refine eventually_all.mpr fun i => ?_
  have h : Tendsto (fun s => ‖group a s i‖) (𝓝[>] (0:ℝ)) (𝓝 3) := by
    have hc : Continuous (fun s => ‖group a s i‖) := by unfold group; fun_prop
    simpa [group,base_norm] using (hc.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
  exact ((h.eventually_const_lt (by norm_num : (2:ℝ) < 3)).and
    (h.eventually_lt_const (by norm_num : (3:ℝ) < 4))).mono fun _ hs => ⟨hs.1.le,hs.2.le⟩

theorem outside_spaced : Spaced outside (1/1000) := by
  have ht := comparison 0 (PointSource.image (1/2))
  rw [point_image,show point 0 = 0 from rfl,dist_zero_left,Tier.basis_unit] at ht
  have he : 10 * ((1:ℝ)/1000 + 1/1000) < dist 0 (PointSource.image (1/2)) := by linarith
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact he
  · exact he.trans_eq (dist_comm _ _)
  exact (hij rfl).elim

theorem exterior (i : Fin 2) :
    10 * ((1:ℝ)/1000 + 1/1000) < dist (outside i) center := by
  obtain ⟨h₀,_,h₁⟩ := Motion.packed (Tier.basis_unit 2) base_range
  have he := comparison (outside i) center
  change dist (point (outside i)) (fromChart p₀ base) ≤ _ at he
  fin_cases i
  · change dist 0 (fromChart p₀ base) ≤ 2 * dist (outside 0) center at he
    change 10 * ((1:ℝ)/1000 + 1/1000) < dist (outside 0) center
    rw [dist_zero_left] at he
    linarith
  change dist (point (PointSource.image (1/2))) (fromChart p₀ base) ≤ 2 * dist (outside 1) center at he
  change 10 * ((1:ℝ)/1000 + 1/1000) < dist (outside 1) center
  rw [point_image,dist_comm p₀] at he
  linarith

private theorem dist_ofLp (x y : Space) : dist x.ofLp y.ofLp ≤ dist x y := by
  rw [dist_eq_norm,dist_eq_norm]
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => PiLp.norm_apply_le (x-y) i

theorem inner_dist {s : ℝ} (hs : 0 < s)
    (hr : ∀ i, 2 ≤ ‖group a s i‖ ∧ ‖group a s i‖ ≤ 4) (i : Fin m) :
    dist (innerWord a s i) center ≤ s * ‖a i‖ := by
  obtain ⟨h₀,h₁,_⟩ := Motion.range (Tier.basis_unit 2) (hr i)
  obtain ⟨h₂,h₃,_⟩ := Motion.range (Tier.basis_unit 2) base_range
  refine (dist_ofLp _ _).trans ?_
  rw [Function.comp_apply,distance h₀ h₂]
  refine (div_le_self dist_nonneg (one_le_mul_of_one_le_of_one_le h₁ h₃)).trans_eq ?_
  rw [group,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hs.le]

theorem inner_size (ha : Function.Injective a) :
    ∃ d A : ℝ, 0 < d ∧ 8*d < A ∧ ∀ᶠ s in 𝓝[>] (0:ℝ),
      10*(A*s) < 1/1000 ∧ (∀ i, dist (innerWord a s i) center < A*s/2) ∧
        Spaced (innerWord a s) (d*s) := by
  have hj : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hu : ∀ᶠ c in 𝓝[>] (0:ℝ), ∀ i j, i ≠ j → c < dist (a i) (a j) :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun hij =>
      hj.eventually_lt_const (dist_pos.mpr (ha.ne hij))
  obtain ⟨c,hc,hc'⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin).and hu).exists
  change 0 < c at hc
  obtain ⟨B,hB⟩ := Finite.exists_le fun i => ‖a i‖
  let d := c/2000
  let A := 8*d + 2*|B| + 1
  have hd : 0 < d := by unfold d; positivity
  have ht : Tendsto (fun s => 10*(A*s)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [mul_zero] using (hj.const_mul A).const_mul (10:ℝ)
  refine ⟨d,A,hd,by unfold A; linarith [abs_nonneg B],?_⟩
  filter_upwards [eventually_mem_set.mpr self_mem_nhdsWithin, group_range a,
    ht.eventually_lt_const (by norm_num : (0:ℝ) < 1/1000)] with s hs hr hh
  change 0 < s at hs
  refine ⟨hh,fun i => (inner_dist hs hr i).trans_lt ?_,?_⟩
  · have hi : ‖a i‖ < A/2 := by unfold A; linarith [hB i,le_abs_self B]
    exact (mul_lt_mul_of_pos_left hi hs).trans_eq (by ring)
  intro i j hij
  have he : c*s ≤ dist (group a s i) (group a s j) := by
    rw [group,group,dist_add_left,dist_eq_norm,← smul_sub,norm_smul,Real.norm_of_nonneg hs.le,
      ← dist_eq_norm,mul_comm]
    exact mul_le_mul_of_nonneg_left (hc' i j hij).le hs.le
  have hg := Motion.separated (Tier.basis_unit 2) (hr i) (hr j) he
  have hi : dist (fromChart p₀ (group a s i)) (fromChart p₀ (group a s j)) ≤
      2 * dist (innerWord a s i) (innerWord a s j) :=
    comparison (innerWord a s i) (innerWord a s j)
  unfold d
  linarith only [hg, hi, mul_pos hc hs]

end Cluster

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Reading
end
