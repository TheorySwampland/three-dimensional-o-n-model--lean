module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Lag
import Mathlib.Tactic.Ring

/-! The lag estimate holds with a single constant on all finite blocks.
It therefore supplies the two-sided time reserve for any local rule
that is eventually available along visits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth

open Asymptotics Critical Filter MeasureTheory NonGaussian
open scoped Topology

def Uniform (l : Filter ℕ) (w : ℕ → ℝ) (K : ℝ) : Prop :=
  ∀ k : ℕ, ∀ᶠ n in l, ∀ i : ℕ, Nat.dist n i ≤ k → w n ≤ K * w i

theorem Uniform.interior {l : Filter ℕ} {w : ℕ → ℝ} {K : ℝ}
    (h : Uniform l w K) (hK : 0 < K) (P : ℕ → Prop) :
    Interior l w P :=
  ⟨1,one_pos,K,hK,fun k _ hn _ => hn.eventually (h k)⟩

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {b : ℝ → ℝ} {s₀ ℓ t₀ β γ η B c : ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hℓ : 0 < ℓ) (hβ : 0 < β) (hβ' : β < 1) (hη : 0 < η)
    (hb : ∀ t ≥ t₀, 0 ≤ b t) (hB : ∀ t ≥ t₀, b t ≤ B)
    (hH : Envelope (exponential b t₀ η) ℓ)
    (hv : ∀ i, Bound (exponential b t₀ η) β (measurement ν S p i ∘ spacing))
    (hγ : β < γ) (hc : 0 < c)
    (h : Persistent (law ν S (probeUnit ν S p) ∘ spacing) Q b t₀ η γ c)

include hν hS hp hℓ hβ hβ' hη hb hB hH hv hγ hc h

theorem Persistent.uniform (s₀ : ℝ) :
    Uniform (visit ν S p Q s₀ ℓ) (cost (exponential b t₀ η) β s₀ ℓ) (max (4/c) 4) := by
  intro k
  have ht (d : ℕ) := (h.cost_shift (s₀ := s₀) hν hS hp hℓ hβ hβ' hη hb hB hH hv
    hγ hc (ℓ*d)).and (h.cost_shift (s₀ := s₀) hν hS hp hℓ hβ hβ' hη hb hB hH hv
      hγ hc (-(ℓ*d)))
  filter_upwards [(eventually_all_finset (Finset.range (k+1))).mpr fun d _ => ht d]
    with n hn i hi
  rcases le_total n i with hni | hin
  · rw [Nat.dist_eq_sub_of_le hni] at hi
    have hu := (hn (i-n) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))).1
    rwa [show time s₀ ℓ n + ℓ * (↑(i-n:ℕ):ℝ) = time s₀ ℓ i by
      unfold time; rw [Nat.cast_sub hni]; ring] at hu
  rw [Nat.dist_eq_sub_of_le_right hin] at hi
  have hu := (hn (n-i) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))).2
  rwa [show time s₀ ℓ n + -(ℓ * (↑(n-i:ℕ):ℝ)) = time s₀ ℓ i by
    unfold time; rw [Nat.cast_sub hin]; ring] at hu

theorem Persistent.reserve {P : ℕ → Prop} (hP : ∀ᶠ n in visit ν S p Q s₀ ℓ, P n) :
    Meet.window (cost (exponential b t₀ η) β s₀ ℓ) =o[visit ν S p Q s₀ ℓ]
      fun n => (reach P n : ℝ) := by
  have hu := h.uniform hν hS hp hℓ hβ hβ' hη hb hB hH hv hγ hc s₀
  exact (hu.interior (by positivity) P).probe hν hS hp hℓ hβ hβ' hH hv hP

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth
end
