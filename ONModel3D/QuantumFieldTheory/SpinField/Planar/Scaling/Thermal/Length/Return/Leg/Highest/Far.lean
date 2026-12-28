module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Leg.Highest.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Leg.Highest.Ranked
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Pole.Highest.Identity

/-! Local and distant columns determine the last nonzero coefficient before projection. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Leg

open Collision Filter QFTInfra.Foundation
open FirstZero.Orbit (Cycle unitReading)
open Pole (ends)
open List (replicate)
open scoped Topology

variable {ν : Path} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
    {q : Cycle} {k d : ℕ}

variable {Γ : Ring.Gauge}

theorem high_far_at (h : SelectedAt ν S z μ Γ q) (P : List Bool) {k : ℕ} (he : P.length = k) :
    Tendsto (fun a => highAt q.main ν z Γ a P (replicate k true)) (cone q) (𝓝 (unitReading μ k : ℂ)) := by
  subst k
  unfold highAt
  exact tendsto_ranked_remote_at h ends true P (L := cone q) (R := Prod.snd) (v := Prod.fst)
    (t := fun a => (Γ.kernel 0 a.1)⁻¹) (cone_snd q)

theorem high_pair_at (h : SelectedAt ν S z μ Γ q) (i j : Bool) :
    ∃ C : ℝ, ∀ᶠ a in cone q, (highAt q.main ν z Γ a [i] [j]).re ≤ C := by
  obtain ⟨c,hc⟩ : ∃ c : ℂ, Tendsto (fun a => highAt q.main ν z Γ a [i] [j]) (cone q) (𝓝 c) := by
    cases j
    · cases i
      · exact ⟨0, high_other_at q h.toSampleAt⟩
      · exact ⟨1, high_near_at q h.toSampleAt⟩
    · exact ⟨unitReading μ 1, high_far_at h [i] (k := 1) rfl⟩
  exact ⟨c.re + 1, ((Complex.continuous_re.tendsto _).comp hc).eventually_le_const
    (lt_add_one _)⟩

theorem far_highest_at (h : SelectedAt ν S z μ Γ q)
    (hd : Terminal.Degree (unitReading μ) (k+1)) (hk : 2 ≤ k+1) :
    Tendsto (fun a : Point 2 × ℝ => farAt q.main ν z Γ k a.1 a.2)
      (cone q) (𝓝 (2 * (1 - ((k+1:ℕ) : ℝ)⁻¹) * unitReading μ (k+1))) := by
  rw [tendsto_iff_ultrafilter]
  intro U hU
  obtain ⟨F,hF,ht⟩ := Stable.cluster U ((high_result_at q h.toSeparatedBound Γ).filter_mono hU)
    (fun i j => by
      obtain ⟨C,hC⟩ := high_pair_at h i j
      exact ⟨C,hC.filter_mono hU⟩)
  have hconst (p : List Bool) (he : p.length = k+1) :
      F p (replicate (k+1) true) = (unitReading μ (k+1) : ℂ) :=
    tendsto_nhds_unique (ht _ _) ((high_far_at h p he).mono_left hU)
  have hz (i) : F (replicate (k+1+1) i) (false::replicate (k+1) true) = 0 :=
    tendsto_nhds_unique_of_eventuallyEq (ht _ _) tendsto_const_nhds
      ((high_zero_at q h.toSampleAt hd i).filter_mono hU)
  have hx := tendsto_nhds_unique (ht [true] [false]) ((high_near_at q h.toSampleAt).mono_left hU)
  have hy := tendsto_nhds_unique (ht [false] [false]) ((high_other_at q h.toSampleAt).mono_left hU)
  rw [← Pole.highest_identity hF hk (hd.positive _ le_rfl) hconst hz hx hy]
  have hr : Tendsto
      (fun a => Top.D (highAt q.main ν z Γ a) (false :: replicate (k+1) true) true false (k+1) 2)
      (U : Filter _) (𝓝 (Top.D F (false :: replicate (k+1) true) true false (k+1) 2)) :=
    (Complex.continuous_re.tendsto _).comp (ht _ _)
  exact hr.congr fun a => high_two_at q.main ν z Γ k a

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Leg
