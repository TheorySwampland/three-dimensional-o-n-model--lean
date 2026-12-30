module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Sensor.Fixed
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The spatial price of each translated test and the temporal price
of a column are summable independently. The resulting bound holds in
operator norm on every finite low coordinate space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Sensor

open Filter Finset MeasureTheory Reference
open Meet.Reading (Hilbert project positive)
open Meet.Restart.Layer (translate)
open Recovery.Letter (Word)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Predict (stationary reading)
open scoped Classical RealInnerProductSpace Topology
open Real

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {N m : ℕ} {K : Channel (width m) A} {p : Letters A}
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (hk : K.push p = p) (hh : Homogeneous p) (D : Detector A X) (hN : D.sites ⊆ box N)
    {I : Type} [Fintype I] {L : ℕ → (I → ℝ) →ₗ[ℝ] Hilbert p}

def Envelope (hk : K.push p = p) (hh : Homogeneous p) (N : ℕ)
    (L : ℕ → (I → ℝ) →ₗ[ℝ] Hilbert p) : Prop :=
  ∀ j : ℕ, ∃ (a : ℕ → ℝ) (b : Site → ℝ), Summable a ∧ Summable b ∧
    (∀ k, 0 ≤ a k) ∧ (∀ u, 0 ≤ b u) ∧ ∀ (k : ℕ) (i : I) (x : Word A N) (u : Site),
      |⟪stationary hk (point x) j,translate hh u (L k (Pi.single i 1))⟫| ≤ b u * a k

theorem exp_sum {c : ℝ} (hc : 0 < c) (B : ℝ) :
    Summable fun k : ℕ => B * exp (-(c*((k:ℝ)+1))) := by
  have hs := (summable_geometric_of_lt_one (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hc))).mul_left (B * exp (-c))
  refine hs.congr fun k => ?_
  rw [mul_assoc,← Real.exp_natCast_mul,← Real.exp_add,show -c+k*(-c) = -(c*((k:ℝ)+1)) by ring]

variable {hk hh} [CompleteSpace X]

theorem Envelope.absolute (h : Envelope hk hh N L) : Absolute hk hh D hN L := by
  intro j
  obtain ⟨a,b,ha,hb,ha₀,hb₀,he⟩ := h j
  let C := Fintype.card I * weight D hN
  have hs := (summable_mul_of_summable_norm ha.norm hb.norm).mul_left C
  refine Summable.of_norm_bounded hs ?_
  rintro ⟨k,u⟩
  change ‖column hk hh D hN L j k u‖ ≤ Fintype.card I * weight D hN * (a k * b u)
  have h₁ := ha₀ k
  have h₂ := hb₀ u
  have h₃ := weight_nonneg D hN
  rw [mul_assoc (Fintype.card I:ℝ)]
  refine columns (by positivity) fun i => ?_
  rw [column_apply,probe_apply,weight,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun x _ => ?_)
  rw [norm_smul,Real.norm_eq_abs,mul_comm _ ‖D.test _‖,mul_comm (a k)]
  exact mul_le_mul_of_nonneg_left (he k i x u) (norm_nonneg _)

theorem Envelope.single (h : Envelope hk hh N L) (j k : ℕ) (i : I) :
    panel hk hh D hN L j k (Pi.single i 1) =
      ∑ x : Word A N, reading hk hh (point x) j (L k (Pi.single i 1)) • D.test (project hN x) := by
  rw [(h.absolute D hN).panel_apply]
  refine probe_sum hk hh D hN _ _ fun x => ?_
  obtain ⟨a,b,_,hb,_,_,he⟩ := h j
  exact Summable.of_norm_bounded (hb.mul_right (a k)) fun u =>
    (Real.norm_eq_abs _).trans_le (he k i x u)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Sensor
end
