module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Word.Action

/-! Choose one converging digit per mesh, keeping every chosen digit
inside the prescribed rectangle on that same mesh. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe

open Critical Filter MeasureTheory StatisticalMechanics
open Equator.Loop.Time
open Recovery.Plane Recovery.Plane.Embedding
open Recovery.Plane.Hole (Reading)
open Light.Plane (samplePoint rectangle observe localNet)
open Selection.Letter.Packet.Field.Plane (zeroRecord)
open NonGaussian (betaChi)
open scoped Topology

def Fits (t : ℕ → ℝ) (D : Set ℂ) (n : ℕ) (b : Reading) : Prop :=
  ∀ x ∈ b.s, samplePoint t n x.1 ∈ D

variable {t : ℕ → ℝ} {d e : ℂ} {D : Set ℂ}

theorem choose_digits (cost : ℕ → Reading → ℝ) (hn : ∀ n b, 0 ≤ cost n b)
    (h : ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∃ b, Fits t D n b ∧ cost n b ≤ ε) :
    ∃ b : ℕ → Reading, (∀ n, Fits t D n (b n)) ∧
      Tendsto (fun n => cost n (b n)) atTop (𝓝 0) := by
  classical
  let P (n j : ℕ) := ∃ b, Fits t D n b ∧ (j = 0 ∨ cost n b ≤ 1/((j:ℝ)+1))
  have h₀ (n) : P n 0 := by
    refine ⟨⟨∅,fun _ => 0,by simp⟩,?_,Or.inl rfl⟩
    intro x hx
    exact (Finset.notMem_empty _ hx).elim
  let k n := Nat.findGreatest (P n) n
  have hk : Tendsto k atTop atTop := by
    refine tendsto_atTop.mpr fun j => ?_
    filter_upwards [eventually_ge_atTop j,h (1/((j:ℝ)+1)) (by positivity)] with n hn hj
    obtain ⟨b,hb,hc⟩ := hj
    exact Nat.le_findGreatest (P := P n) hn ⟨b,hb,Or.inr hc⟩
  have hp (n) : P n (k n) := Nat.findGreatest_spec (P := P n) (Nat.zero_le n) (h₀ n)
  choose b hb hc using hp
  refine ⟨b,hb,squeeze_zero' (.of_forall fun n => hn n (b n)) ?_
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hk)⟩
  filter_upwards [hk.eventually (eventually_gt_atTop 0)] with n hpos
  exact (hc n).resolve_left hpos.ne'

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {U : Ultrafilter ℕ} {V : Ultrafilter Light.Index}

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {μ : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure μ π G (fun n => Recovery.Strong.Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hu : (U : Filter ℕ) ≤ atTop) (hv : (V : Filter Light.Index) ≤ Light.mesh U)
    (ht : Tendsto t atTop atTop) (he : ∀ n, (a n).val = (Real.exp (t n))⁻¹)

local notation "j₀" => j r hν hS ha hl hn hu hv ht he
local notation "htU" => ht.mono_left hu

theorem local_multiplier {H : Field 2 → ℝ} (hH : Measurable[zeroRecord] H)
    (hb : ∀ φ, |H φ| ≤ 1)
    (h : ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∃ b, Fits t (rectangle d e) n b ∧
      (∫ ξ, (b.value (π n ξ) - H (G ξ))^2 ∂ρ) ≤ ε) :
    ∃ B ∈ localNet hν hv htU (rectangle d e), IsSelfAdjoint B ∧
      ∀ x, B (j₀ x) = j₀ (Sheet.multiplier μ H hH hb x) := by
  obtain ⟨b,hfit,hc⟩ := choose_digits
    (fun n b => ∫ ξ, (b.value (π n ξ) - H (G ξ))^2 ∂ρ)
    (fun _ _ => integral_nonneg fun _ => sq_nonneg _) h
  let P (i : ℕ) := (b i).s.image Prod.fst
  have hi : Light.Plane.InRect V t (rectangle d e) (fun i _ => P i) := by
    refine ⟨d,e,Set.Subset.refl _,.of_forall fun p x hx => ?_⟩
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
    exact hfit p.1 j hj
  have ho := Reading.multiplier_on b P hv
    (fun _ _ hj => Finset.mem_image_of_mem Prod.fst hj)
  exact ⟨observe hν hv htU (Reading.multiplier b),Light.Plane.observe_mem hν hv htU hi ho,
    digit_self hν hu hv ht b,digit_action r hν hS ha hl hn hu hv ht he hH hb hc⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Probe
end
