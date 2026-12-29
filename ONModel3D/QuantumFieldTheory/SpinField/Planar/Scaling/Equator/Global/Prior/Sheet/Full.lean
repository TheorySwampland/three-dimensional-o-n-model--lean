module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Sheet.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Trial
import Mathlib.Tactic.Linarith

/-! The two-panel comparison in the free state of the whole lattice,
for a trial beside a sparse exact record. The bound uses only finite
volumes in which the sampled boxes meet the bridges. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Sheet

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram Finset
open NonGaussian (boxSum betaChi)
open NonGaussian.Threshold (betaChi_pos boxSum_pos)
open Window Window.Bridge
open Window.Ramp (Panel Rate Ready)
open UniqueCFT.Entropy (cmi)

variable {c : Site} {r m : ℕ} {Λ J S U V : Finset Site} {H N M D C ν P Q K : ℝ}
    {μ : ProbabilityMeasure (SpinConfiguration 2)}
    {Ω : Type} [MeasurableSpace Ω] {ρ : ProbabilityMeasure Ω}

theorem whole_mean (a : Calibration μ D C ν) (s : Scale D C ν N M m)
    (g : Ramp.Gap c r J) (hw : 1 / g.width ≤ N) (hr : 8*N ≤ r)
    (L R Y : Ω → Panel) (A : Ω → Finset Site)
    (hl : ∀ t, (L t).Fits g.left.band M) (hu : ∀ t, (R t).Fits g.right.band M)
    (hv : ∀ t, (Y t).Fits U M) (hU : U ⊆ g.middle)
    (ha : ∀ t, A t ⊆ U) (hh : 1 ≤ H) (ho : ∀ t, Thin (J ∪ A t) Q)
    (hP : 0 ≤ P) (w : ∃ᶠ Λ in atTop, Mean μ ρ g.left.band g.right.band
      (fun t => J ∪ A t) Λ r P)
    (hi : Integrable (fun t => g.cross (Ramp.White.table a.free (boxSum μ r))
      (L t) (R t) (Y t) (A t)) ρ.toMeasure) :
    (∫ t, g.cross (Ramp.White.table a.free (boxSum μ r))
      (L t) (R t) (Y t) (A t) ∂ρ.toMeasure) ≤ loss C D M m H P Q := by
  have hs (t) : J ∪ A t ⊆ J ∪ U := union_subset_union (Subset.refl J) (ha t)
  refine sampled_limit a.free C D M m hh hP hs w hi (fun t z hz => ?_)
  rw [cross_excess _ _ _ (hl t).1 (hu t).1] at hz
  have he := excess_limit a.free (boxSum μ r) (L t).read (background (J ∪ A t) (Y t)) (R t).read
  filter_upwards [he.eventually (lt_mem_nhds hz),eventually_ge_atTop (L t).support,
    eventually_ge_atTop (R t).support,eventually_ge_atTop (Y t).support,
    eventually_ge_atTop (J ∪ A t),eventually_ge_atTop (move c (box (4*r)))]
      with Λ h l u v hΛ ht
  rw [excess_free μ g (hl t).1 (hu t).1 ((hv t).1.trans hU) l u v hΛ] at h
  have hb := finite_info l u (panel (Y t) (boxSum μ r) v) a s g hw hr (hl t) (hu t)
    (panel_nonneg (Y t) _ v)
    (panel_price (Y t) _ v (boxSum_pos a.free _) s.price (hv t)) ht hh (ho t)
  refine (h.trans_le hb).trans_le ?_
  exact control_subset (hl t).1 (hu t).1 hh fun x y => (miss_bounds a.free _ x y _).1

theorem trial_mean (a : Calibration μ D C ν) (d : Rate) (q : ℕ) (hk : 0 ≤ K) :
    ∀ᶠ N : ℝ in atTop, ∀ {c : Site} {r : ℕ} {J U : Finset Site} (g : Ramp.Gap c r J),
      Ready d r g.width N → ∀ {L R : Panel}, L.Fits g.left.band (N^(96*d.p)) →
      R.Fits g.right.band (N^(96*d.p)) →
      ∀ {Ω : Type} [MeasurableSpace Ω] (ρ : ProbabilityMeasure Ω) (Y : Ω → Panel)
        (A : Ω → Finset Site), U ⊆ g.middle → (∀ t, (Y t).Fits U (N^d.p)) →
      (∀ t, A t ⊆ U) → (∀ t, Thin (J ∪ A t) (N^q)) →
      (∃ᶠ Λ in atTop, Mean μ ρ g.left.band g.right.band (fun t => J ∪ A t) Λ r
        (K / N^(Window.Bridge.exponent d.p q))) →
      Integrable (fun t => g.cross (Ramp.White.table a.free (boxSum μ r)) L R (Y t) (A t))
        ρ.toMeasure →
      (∫ t, g.cross (Ramp.White.table a.free (boxSum μ r)) L R (Y t) (A t) ∂ρ.toMeasure) ≤
        d.C / N^d.α := by
  filter_upwards [powers a d.p q hk,eventually_ge_atTop (8:ℝ)] with N hn h₈
  obtain ⟨m,H,hh,s,hloss⟩ := hn
  intro c r J U g h L R hl hu Ω inst ρ Y A hi hv ha ho w hf
  have hN := s.large
  obtain ⟨_,hr,hw,hm,hden⟩ := ready d g h₈ h
  have hv' (t) : (Y t).Fits U (N^(96*d.p)) :=
    ⟨(hv t).1, fun i hi => ⟨((hv t).2 i hi).1,((hv t).2 i hi).2.trans hm⟩⟩
  have hb := whole_mean a s g hw hr (fun _ => L) (fun _ => R) Y A
    (fun _ => hl) (fun _ => hu) hv' hi ha hh ho (by positivity) w hf
  exact (hb.trans hloss).trans hden

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Sheet
