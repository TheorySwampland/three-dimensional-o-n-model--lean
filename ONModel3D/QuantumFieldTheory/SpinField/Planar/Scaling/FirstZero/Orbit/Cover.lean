module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Split
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Unique.Compare
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Smoothing
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Linear
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.CutBound

/-! Choose the translation moduli in both directions before fixing
the sample. The comparison then bounds each collision reading by
the moment of any pair of sufficiently small probability bumps. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit

open Critical Collision Filter QFTInfra.Foundation
open Return (Tail)
open Collision.Split (Covers bump_concentrates)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (IsUnitBumpAt shiftProbe)
open scoped Topology

variable {ν : State} {z : UnitFn} {Δ : ℝ}

theorem compare_covers_on (h : SeparatedBound ν z) (k : ℕ) {x y : Point 2} (hxy : x ≠ y) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ {S : LatticeFamily} {μ : FieldLaw 2} {U : Tail},
      Snapshot ν S z μ U → ∀ {r : ℝ} {f F g G : RealTest}, r ≤ δ →
      IsUnitBumpAt f x δ → IsUnitBumpAt g y δ → Window F → Window G →
      Covers r f F → Covers r g G → repeated μ k f g ≤ repeated μ k F G + C*r := by
  obtain ⟨s,A,hs,hA,hsx⟩ := uniform_translation_on h k x y hxy
  obtain ⟨t,B,ht,hB,hty⟩ := uniform_translation_on h k y x hxy.symm
  let δ := min (s/2) t
  have hδ : δ ≤ s/2 := min_le_left _ _
  have hδs := hδ.trans (half_le_self hs.le)
  have hδt : δ ≤ t := min_le_right _ _
  refine ⟨δ,A+B,lt_min (half_pos hs) ht,add_pos hA hB,?_⟩
  intro S μ U hh r f F g G hr hf hg hF hG hfc hgc
  obtain ⟨v,hv,hvr,hvG⟩ := hh.comparison ⟨hg.hasCompactSupport,hg.nonneg⟩ hG hF hgc k
  have hvg : IsUnitBumpAt (shiftProbe v g) y s := by
    apply Rotation.recenter (hg.shift v)
    rw [add_comm y v,dist_add_self_left]
    linarith only [hvr,hr,hδ]
  obtain ⟨u,hu,hur,huF⟩ := hh.comparison ⟨hf.hasCompactSupport,hf.nonneg⟩ hF
    ⟨hvg.hasCompactSupport,hvg.nonneg⟩ hfc k
  have h₁ := (abs_le.mp ((hsx hh _ _ (hf.mono hδs) hvg u hu (hur.trans (hr.trans hδs))).trans
    (mul_le_mul_of_nonneg_left hur hA.le))).1
  have h₂ := (abs_le.mp ((hty hh _ _ (hg.mono hδt) (hf.mono hδt) v hv (hvr.trans (hr.trans hδt))).trans
    (mul_le_mul_of_nonneg_left hvr hB.le))).1
  rw [repeated_comm μ k (shiftProbe v g),repeated_comm μ k G] at hvG
  rw [repeated_comm μ k (shiftProbe v g),repeated_comm μ k g] at h₂
  linarith only [huF,hvG,h₁,h₂]

theorem window_perturb {x : Point 2} {p u : RealTest} {r ε : ℝ}
    (hp : IsUnitBumpAt p x r) (hu : Window u) (hε : 0 < ε) : Window (p + ε • u) :=
  Split.window_perturb hp hu hε

theorem reading_le_bump_on (h : SeparatedBound ν z) (k : ℕ) {x y : Point 2} (hxy : x ≠ y) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ {S : LatticeFamily} {μ : FieldLaw 2} {U : Tail},
      Snapshot ν S z μ U → ∀ {r : ℝ} {p q : RealTest}, 0 < r → 2*r ≤ δ →
      IsUnitBumpAt p x r → IsUnitBumpAt q y r →
      reading μ k x y ≤ repeated μ k p q + C*(2*r) := by
  obtain ⟨δ,C,hδ,hC,hcover⟩ := compare_covers_on h k hxy
  refine ⟨δ,C,hδ,hC,?_⟩
  intro S μ U hh r p q hr hrδ hp hq
  have hf := bump_concentrates x
  have hg := bump_concentrates y
  obtain ⟨u,hu,hp'⟩ := Split.smoothing hr hp
  obtain ⟨v,hv,hq'⟩ := Split.smoothing hr hq
  have h₀ : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun ε : ℝ => repeated μ k (p + ε • u) (q + ε • v))
      (𝓝[>] 0) (𝓝 (repeated μ k p q)) := by
    simpa only [Function.comp_def,zero_smul,add_zero] using
      ((continuous_repeated_add_smul hh.regular.products k p u q v).tendsto (0,0)).comp (h₀.prodMk_nhds h₀)
  refine ge_of_tendsto (hlim.add_const _) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨s,hs,hf'⟩ := hp' ε hε
  obtain ⟨t,ht,hg'⟩ := hq' ε hε
  refine le_of_tendsto (hh.repeat_reading k hxy _ _ hf hg) ?_
  filter_upwards [hf.eventually_bump hδ,hg.eventually_bump hδ,hf.eventually_bump hs,
    hg.eventually_bump ht] with j hj hj' hfj hgj
  exact hcover hh hrδ hj hj' (window_perturb hp hu hε) (window_perturb hq hv hε)
    (hf' _ hfj) (hg' _ hgj)

theorem compare_covers (h : Regular ν z Δ) (k : ℕ) {x y : Point 2} (hxy : x ≠ y) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ {S : LatticeFamily} {μ : FieldLaw 2} {U : Tail},
      Sample ν S z μ Δ U → ∀ {r : ℝ} {f F g G : RealTest}, r ≤ δ →
      IsUnitBumpAt f x δ → IsUnitBumpAt g y δ → Window F → Window G →
      Covers r f F → Covers r g G → repeated μ k f g ≤ repeated μ k F G + C*r := by
  obtain ⟨δ,C,hδ,hC,hb⟩ := compare_covers_on h.separated k hxy
  exact ⟨δ,C,hδ,hC,fun hs => hb hs.snapshot⟩

theorem reading_le_bump (h : Regular ν z Δ) (k : ℕ) {x y : Point 2} (hxy : x ≠ y) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ {S : LatticeFamily} {μ : FieldLaw 2} {U : Tail},
      Sample ν S z μ Δ U → ∀ {r : ℝ} {p q : RealTest}, 0 < r → 2*r ≤ δ →
      IsUnitBumpAt p x r → IsUnitBumpAt q y r →
      reading μ k x y ≤ repeated μ k p q + C*(2*r) := by
  obtain ⟨δ,C,hδ,hC,hb⟩ := reading_le_bump_on h.separated k hxy
  exact ⟨δ,C,hδ,hC,fun hs => hb hs.snapshot⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit
