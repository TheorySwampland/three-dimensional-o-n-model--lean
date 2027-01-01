module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Profile.Source
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The finite physical grid supplies the exponential price used by both
ordinary and marked interpolation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Critical NonGaussian MeasureTheory Stress.Fixed Real Set
open Equator.Quiet.Profile.Insertion (Frame cut cut_zero cut_one cut_compact cut_mem cut_smooth)
open Equator.Quiet.Profile (codim gain gain_pos)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open scoped Topology ContDiff

namespace Parameter

variable {F : Frame} {w : Window} {a u v K D α U A B C L M t s ρ : ℝ} {x y z c : Point 2}
    {Ω f g : Point 2 → ℝ} {n m j : ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}

variable {W : Point 2 → ℝ}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q : E → Point 2 → ℝ} {r : E}

variable {V : ℝ} {hν : IsFreeBoundaryState betaChi F.ν}


open Equator.Quiet.Profile.Insertion (PositiveSource CompactSource Pricing)
open Source.Tail (Mixture Patch)
open Moment.Trial (SourceData)
open Source.Expansion (compact affine)

variable {d : State w} {H : ℝ}


def Ready (F : Frame) {B : ℝ} (P : Pricing F.ν B) (K : ℝ) :=
  13568 ≤ B ∧ basePrice K+1 ≤ B ∧ 0 < F.ρ ∧ F.ρ ≤ 1/4 ∧
    exp (-F.t) ≤ 1/4 ∧ 1 ≤ exp F.t ∧ P.n ≤ ⌈1*exp F.t⌉₊

theorem Height.patch (h : Height w c U Ω) (ho : Optics.Constants F.ν K)
    (hc : Continuous Ω) (hf : 1 ≤ w.f) {P : Pricing F.ν B}
    (hr : Ready F P K) (hd : Accept w L c x d) :
    Patch F P (F.source (cut w.f) Ω) (input w d) (F.mass (F.source (cut w.f) Ω)) := by
  obtain ⟨hB,hb,hρ,hρ',ht,hp,hn⟩ := hr
  have hm := Mixture.budget hρ' ht hd.wide.compact c hB hd.height
  have hs := (h.sources ho hc hf).1
  exact hm.patch hρ ⟨hs.toCompactSource,fun y =>
    ⟨hs.nonneg y,(hs.range y).2.trans (by linarith only [hb])⟩⟩
    ⟨hd.source.toCompactSource,fun y =>
    ⟨hd.positive y,(hd.source.range y).2.trans (by linarith only [hB])⟩⟩
    le_rfl (by simpa only [one_mul] using hp) hn

theorem ready (F : Frame) (P : Pricing F.ν B) (hB : 13568 ≤ B)
    (hb : basePrice K+1 ≤ B) (hρ : 0 < F.ρ) (hρ' : F.ρ ≤ 1/4)
    (ht : 4 ≤ exp F.t) (hn : (P.n:ℝ) ≤ exp F.t) : Ready F P K := by
  refine ⟨hB,hb,hρ,hρ',?_,by linarith only [ht],?_⟩
  · rw [exp_neg,one_div]
    exact inv_anti₀ (by norm_num) ht
  rw [one_mul]
  exact_mod_cast hn.trans (Nat.le_ceil (exp F.t))

end Parameter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
