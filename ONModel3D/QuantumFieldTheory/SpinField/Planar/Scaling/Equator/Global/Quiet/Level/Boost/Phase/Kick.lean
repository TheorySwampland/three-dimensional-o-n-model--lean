module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Boost.Phase.Match
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

/-! Construct a localized correction for every standard boost at fixed radial cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Phase

open Critical Filter MeasureTheory Set
open Planar.Recovery.Plane (space project vacuum)
open UniqueCFT.Geometry.Wedge
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet planeNet_monotone planeNet_open planeNet_local)
open Fold (op)
open Tangent (symbol)
open scoped Topology ComplexConjugate

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M N : VonNeumannAlgebra H} {G : Ground H} {Q : FieldLaw 2} {j : space Q →ₗᵢ[ℂ] H}
    {U V : Motion H} {A B : H →L[ℂ] H} {F L : Field 2 → ℂ} {f : Field 2 → ℝ}
    {s t : ℝ}
local notation "𝓜" => planeNet G.net

open Tangent (opposite)
open Radial (Datum signed)
open Stride (Kick)
open Rigid.Special.Axis.Transfer (planeComplex)
open UniqueCFT.Modular (standard)
open Metric

variable {m : MomentFamily 2} {hm : RepresentsMoments Q m} {c Δ T : ℝ}
    {ht : ∀ θ, MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure}
    {hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ}
    (hr : FirstZero.RegularLaw (Q.map fun w => c • w)) (hΔ : Δ ∈ Ioo (0:ℝ) 1)

def compact {n : ℕ} (a : Datum hu ht hm n) (T : ℝ) :=
  expVector ((a.total hu hr hΔ T).exp_mem rate_pos (Radial.scale_pos Δ T))

variable {n : ℕ} {a : Datum hu ht hm n}

def Realized (j : space Q →ₗᵢ[ℂ] H) (a : Datum hu ht hm n) (T : ℝ)
    (k : Kick G (j (compact hr hΔ a T))) : Prop :=
  ∃ D : Set ℂ, Bornology.IsBounded D ∧ ∀ s,
    HasPhase j (a.initial - opposite ht a.initial) (-(s*T)) (𝓜 D) (k.phase s)

theorem realize (d : Data G j hm c Δ) (ha : AngleReach j (standard G.base.1 G.base.2) ht)
    (b : ∀ i, RayAction (G.net.cut 0) j (a.sample i)) (T : ℝ) :
    ∃ k, Realized hr hΔ j (G := G) a T k := by
  obtain ⟨R,hR⟩ := (IsCompact.image (Radial.signed_compact (3-Δ) n) coordinates).isBounded.subset_ball 0
  have hs := d.screen isOpen_ball isBounded_ball a.sides hR
  choose P hP using fun s : ℝ => hs (-(s*T))
  refine ⟨⟨P,fun s D ho => d.fixed a.sides (hP s) isBounded_ball ho,⟨R,fun s => (hP s).back⟩,
    fun t => ?_⟩,ball 0 R,isBounded_ball,hP⟩
  exact matched d.vacuum_eq ha b
    (Real.sqrt_pos_of_pos (add_pos_of_nonneg_of_pos (size_nonneg Δ) zero_lt_one))
    (a.tame hu hr hΔ) a.limit T ((a.total hu hr hΔ T).exp_mem rate_pos (Radial.scale_pos Δ T)) hP t

theorem far {R : ℝ} {i n : ℕ} (hi : R^2 < i) (hn : R^2 < n) (d : ℝ) :
    Disjoint (planeComplex '' tsupport (signed d i - signed d n)) (closure (ball (0:ℂ) R)) := by
  refine disjoint_left.mpr ?_
  rintro _ ⟨p,hp,rfl⟩ h
  have hs := closure_ball_subset_closedBall h
  rw [mem_closedBall,dist_zero_right,coordinate_norm] at hs
  have ht := pow_le_pow_left₀ (norm_nonneg _) hs 2
  have hc : Continuous (fun q : Critical.Rotation.Plane => ‖q‖^2) := continuous_norm.pow 2
  apply notMem_tsupport_iff_eventuallyEq.mpr _ hp
  filter_upwards [(hc.continuousAt (x := p)).eventually (gt_mem_nhds (ht.trans_lt hi)),
    (hc.continuousAt (x := p)).eventually (gt_mem_nhds (ht.trans_lt hn))] with q h₁ h₂
  rw [Pi.sub_apply,signed,signed,Radial.value_eq d i (le_of_lt h₁),Radial.value_eq d n (le_of_lt h₂),
    sub_self,Pi.zero_apply]

theorem common (d : Data G j hm c Δ) (a : ∀ n, Datum hu ht hm n)
    (k : ∀ n, Kick G (j (compact hr hΔ (a n) T))) (h : ∀ n, Realized hr hΔ j (a n) T (k n))
    (R : ℝ) : ∃ N, ∀ n ≥ N, Stride.Common (k n) (k N) R := by
  obtain ⟨N,hN⟩ := exists_nat_gt (R^2)
  refine ⟨N,fun n hn s => ?_⟩
  obtain ⟨D,hd,hD⟩ := h n
  obtain ⟨E,he,hE⟩ := h N
  have hf := far (hN.trans_le (Nat.cast_le.mpr hn)) hN (3-Δ)
  exact ⟨d.agree (a n).sides (a N).sides (hD s) (hE s) hd he hf,
    d.agree (a n).sides (a N).sides (hD s).inv (hE s).inv hd he hf⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Boost.Phase
end
