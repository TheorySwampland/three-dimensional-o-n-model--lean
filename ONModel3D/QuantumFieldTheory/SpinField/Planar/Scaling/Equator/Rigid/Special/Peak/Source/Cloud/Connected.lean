module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cloud.Endpoint

/-! The compact source limit is defined from the analytic table
and the reference profile alone. In particular there is no choice
of lattice subsequence for either insertion or either hole. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point)
open scoped Topology
open Mixed (Table)
open Stress.Fixed
open Critical NonGaussian
open Equator.Quiet.Profile.Insertion (Frame)

variable {F : ℕ → Frame} {a b c : ℕ → ℝ} {z : ℕ → Site} {d B C R M : ℝ}
    {u : Ultrafilter ℕ} {g w : ℕ → Point 2 → ℝ} {φ : ℝ → ℝ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {f ω : Point 2 → ℝ} {y : Point 2}

def fixedPair {t : ℕ → ℝ} {X : ℕ → Observable} (A : Table u ν t X)
    (φ : ℝ → ℝ) (f ω : Point 2 → ℝ) (x y : Point 2) (q : ℝ × ℝ) :=
  combined A f x y (exp (-q.1)) (exp (-q.2)) (coefficientValue φ q.1 (f x) (ω x))
    (coefficientValue φ q.1 (f y) (ω y))

def compactPair {t : ℕ → ℝ} {X : ℕ → Observable} (A : Table u ν t X)
    (φ : ℝ → ℝ) (f ω : Point 2 → ℝ) (x y : Point 2) :=
  limUnder shrinking (fixedPair A φ f ω x y)

theorem compact_limit (A : Table u ν (time F) (Reference.reading F a))
    (h : Setup u F ν (Reference.reading F a)) (he : ∀ᶠ i in u, Background R M (g i))
    (hg : tracks u g f) (hz : Tendsto (fun i => (F i).position (z i)) u (𝓝 y))
    (hy : y ≠ 0) (hp : ∀ᶠ i in u, (F i).Pairing (g i) (z i) d d C)
    (hx : Endpoint u F a b 0 g w φ (f 0) (ω 0) d B)
    (hy' : Endpoint u F a c z g w φ (f y) (ω y) d B) :
    Tendsto (fun i => (F i).pair (b i) (c i) (z i) (g i) (w i) / a i^2)
        u (𝓝 (compactPair A φ f ω 0 y)) ∧
      Tendsto (fixedPair A φ f ω 0 y) shrinking (𝓝 (compactPair A φ f ω 0 y)) := by
  refine endpoint_limit (P := fixedPair A φ f ω 0 y) hp hx hy' ?_
  have h₀ : Tendsto (fun i => (F i).position 0) u (𝓝 0) := by simp [Frame.position_zero]
  have hl := tendsto_exp_neg_atTop_nhds_zero.const_mul 8
  rw [mul_zero] at hl
  rw [shrinking, eventually_curry_iff]
  filter_upwards [hl.eventually_lt_const (dist_pos.mpr hy.symm)] with r hr
  filter_upwards [eventually_ge_atTop r] with s hs
  exact corrected_limit A h he hg (exp_pos (-r)) (exp_pos (-s))
    (exp_le_exp.mpr (neg_le_neg hs)) (p := fun _ => 0) h₀ hz hr _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cloud
end
