module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read.Origin
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Geometry.Probe

/-! Test a real heat bond against an arbitrary exterior lattice observable.
The same norm bound applies to an error supported on the exterior,
with the scale chosen before the lattice limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read

open Critical MeasureTheory Filter
open NonGaussian (betaChi)
open QFTInfra.Foundation QFTInfra.CFT
open Thermal.Bond (Magnetic)
open Thermal.Bond.Single
open Stress (WardMoments magneticExtension)
open Stress.Insertion.Radial (Space flow BoundedOrbit)
open Stress.Multiple.Expansion.Window
open Planar.Recovery.Layer.Match.Sphere (Row)
open Equator.Rigid (normalizedKernel normalizedLaw line)
open scoped Topology InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {f : RealTest} {Q : FieldLaw 2} {u : ℕ → ℕ} {Δ : ℝ}
    {ι : Type} [Fintype ι] {A : Table ι} {s : Spacing}

open Planar.Recovery
open Planar.Recovery.Strong.Magnetic (info info_le info_mono)
open Planar.Recovery.Strong.Exterior (Cylinder)
open Planar.Recovery.Layer.Match.Sphere (unit)
open Barrier.Compact (Weak StrongOn Retained)
open Thermal.Bond (Vector D P D_pos norm_P probe direction)
open scoped BoundedContinuousFunction

variable {v w : Magnetic Q} {ρ K : ℝ} {p : Ultrafilter ℕ} {t : Spacing}
    {F : Thermal.Bond.Test} {hS : IsRawField S} {hu : ∀ i, 0 < u i}

open Stress.Shear.Net.Window (Atom)
open Thermal.Bond (Observable ball exterior_pair)
open StatisticalMechanics
open Critical.Interaction
open Stress.Geometry (interaction_radius radius_smul)

variable {n : ℕ} {X : Observable}

local notation "rad" => Thermal.Bond.width

def Far (n : ℕ) (s : Spacing) (X : Observable) : Prop :=
  DependsOn X (ball (rad (s.val/8) n) : Set Site)ᶜ

def response (ν : Thermal.Bond.State) (n : ℕ) (X : Observable) : ℝ :=
  ⟪original ν n,vector ν X⟫_ℝ

theorem response_eq (ν : Thermal.Bond.State) (n : ℕ) (X : Observable) :
    response ν n X = (D ν (rad 1 n))⁻¹ *
      ∫ σ, Thermal.Unit.U ν 0 σ * X σ ∂ν.toMeasure := by
  rw [response,original,real_inner_smul_left,real_inner_comm,vector,vector,
    ContinuousMap.inner_toLp]
  simp only [starRingEnd_apply,star_trivial]

theorem Far.pair (hX : Far n s X) (hν : IsFreeBoundaryState betaChi ν) :
    response ν n X = ⟪innerWall ν s n,vector ν X⟫_ℝ := by
  rw [response_eq,innerWall,real_inner_smul_left,real_inner_comm,← predicted_heat,
    predicted,vector,vector,ContinuousMap.inner_toLp]
  simp only [starRingEnd_apply,star_trivial,ContinuousMap.coe_mk]
  refine congrArg (_ * ·) (exterior_pair hν _ (Thermal.Unit.U ν 0) X ?_)
  intro σ η
  apply hX
  intro x hx
  exact dite_eq_right hx

theorem innerWall_bound (hν : IsFreeBoundaryState betaChi ν) (h : Retained ν ρ K n)
    (hn : 1 ≤ rad (s.val/8) n) (hs : s.val ≤ 1) :
    ‖innerWall ν s n‖ ≤ K * (s.val/8)^(-ρ) := by
  let R := rad 1 n
  let a := s.val/8
  have ha : 0 < a := div_pos s.property (by norm_num)
  have ha' : a ≤ 1 := by dsimp only [a]; linarith only [hs]
  have h₂ : rad a n ≤ R :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ha' (Nat.cast_nonneg _))
      (by norm_num)
  have hR := zero_lt_one.trans_le (hn.trans h₂)
  have hx := h.2 _ hn h₂
  change (rad a n)^ρ * D ν (rad a n) ≤ K * R^ρ * D ν R at hx
  rw [show rad a n = a * R from by unfold R Thermal.Bond.width; ring,
    Real.mul_rpow ha.le hR.le] at hx
  rw [innerWall_norm hν]
  change D ν (rad a n) / D ν R ≤ K * a^(-ρ)
  rw [show rad a n = a * R from by unfold R Thermal.Bond.width; ring,
    div_le_iff₀ (D_pos hν _),Real.rpow_neg ha.le]
  have h₃ := Real.rpow_pos_of_pos ha ρ
  have h₄ := Real.rpow_pos_of_pos hR ρ
  field_simp
  exact le_of_mul_le_mul_right (by linarith only [hx]) h₄

theorem Far.bound (hX : Far n s X) (hν : IsFreeBoundaryState betaChi ν)
    (h : Retained ν ρ K n) (hn : 1 ≤ rad (s.val/8) n) (hs : s.val ≤ 1) :
    |response ν n X| ≤ K * (s.val/8)^(-ρ) * ‖vector ν X‖ := by
  rw [hX.pair hν]
  exact (abs_real_inner_le_norm ..).trans (mul_le_mul_of_nonneg_right
    (innerWall_bound hν h hn hs) (norm_nonneg _))

def specimen (Q : FieldLaw 2) (Δ : ℝ) (s : Spacing) (a : Atom) :=
  (Dual.remote Δ (block Q a.val)).shrink Δ s

def observation (ν : Thermal.Bond.State) (hS : IsRawField S) (f : RealTest) (Q : FieldLaw 2)
    (Δ : ℝ) (s : Spacing) (a : Atom) {n : ℕ} (hn : 0 < n) : Observable :=
  ⟨fun σ => (specimen Q Δ s a).apply
    ((probeUnit ν S f (reciprocal n hn)).val • S (reciprocal n hn) σ),
    (specimen Q Δ s a).continuous_apply.comp
      ((lattice_scaled hS (probeUnit ν S f)).continuous (reciprocal n hn))⟩

theorem block_inside (Q : FieldLaw 2) (a : Atom) : (block Q a.val).inside := by
  intro i
  refine ⟨a.property.1 i,fun x hx => ?_⟩
  rw [interaction_radius]
  exact a.property.2 i x hx

theorem specimen_support (Q : FieldLaw 2) (Δ : ℝ) (s : Spacing) (a : Atom) :
    Supported {x | s.val/4 < Interaction.radius x} (specimen Q Δ s a) := by
  have h := Dual.remote_out (block_inside Q a) Δ
  refine ⟨fun i => placeTest_compact _ _ _ (h.1 i),fun i x hx => ?_⟩
  obtain ⟨y,hy,rfl⟩ := Planar.Recovery.Layer.Match.Sphere.scale_support Δ s (h.1 i) hx
  change s.val/4 < Interaction.radius (s.val • y)
  rw [interaction_radius,radius_smul s.property.le,← interaction_radius]
  exact (show s.val/4 = s.val * (1/4) by ring).trans_lt
    (mul_lt_mul_of_pos_left (h.2 i hy) s.property)

theorem observation_far (ν : Thermal.Bond.State) (hS : IsRawField S)
    (f : RealTest) (Q : FieldLaw 2) (Δ : ℝ) (s : Spacing) (a : Atom) (hn : 0 < n) :
    Far n s (observation ν hS f Q Δ s a hn) := by
  let a₀ := reciprocal n hn
  let R := specimen Q Δ s a
  let Z := probeUnit ν S f
  intro σ τ he
  refine congrArg R.rule (funext fun i => ?_)
  let g := componentTest (N := 2) (R.color i) (R.test i)
  have hs := ((lattice_scaled hS Z) a₀).2
  refine ((hs σ g).congr_fun ?_).unique (hs τ g)
  intro x
  by_cases hx : x ∈ ball (rad (s.val/8) n)
  · have hh : Interaction.radius (fun j => a₀.val * (x j:ℝ)) ≤ s.val/4 := by
      unfold a₀
      rw [Thermal.Bond.radius_sample,div_le_iff₀ (Nat.cast_pos.mpr hn)]
      refine (Thermal.Bond.mem_ball.mp hx).le.trans ?_
      have hp : 0 < s.val := s.property
      unfold Thermal.Bond.width
      nlinarith only [hp,show 0 < (n:ℝ) from Nat.cast_pos.mpr hn]
    have hg : g (fun j => a₀.val * (x j:ℝ)) = 0 := by
      by_contra hg'
      exact hh.not_gt ((specimen_support Q Δ s a).2 i
        (Stress.Geometry.Probe.component_support _ _ (subset_tsupport _ hg')))
    rw [hg,inner_zero_left,inner_zero_left]
  rw [he x hx]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Read
end
