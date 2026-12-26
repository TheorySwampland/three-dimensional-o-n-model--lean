module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Unique.Bound
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Linear
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.CutBound

/-! Two successive comparisons with finite averages of translates.
Only the original probability bumps and their translates enter the
translation estimate. The covering functions can be much larger. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split

open Critical Filter QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (IsUnitBumpAt shiftProbe)
open scoped Topology

variable {μ : FieldLaw 2} {x y : Point 2}

private theorem compare_covers (ht : Translation μ) (hc : Comparison μ)
    (k : ℕ) (hxy : x ≠ y) :
    ∃ δ C : ℝ, 0 < δ ∧ ∀ {r : ℝ} {f F g G : RealTest}, r ≤ δ →
      IsUnitBumpAt f x δ → IsUnitBumpAt g y δ → Window F → Window G →
      Covers r f F → Covers r g G → repeated μ k f g ≤ repeated μ k F G + C*r := by
  obtain ⟨s,A,hs,hA,hsx⟩ := ht k x y hxy
  obtain ⟨t,B,ht,hB,hty⟩ := ht k y x hxy.symm
  let δ := min (s/2) t
  have hδ : δ ≤ s/2 := min_le_left _ _
  have hδs := hδ.trans (half_le_self hs.le)
  have hδt : δ ≤ t := min_le_right _ _
  refine ⟨δ,A+B,lt_min (half_pos hs) ht,?_⟩
  intro r f F g G hr hf hg hF hG hfc hgc
  obtain ⟨v,hv,hvr,hvG⟩ := hc ⟨hg.hasCompactSupport,hg.nonneg⟩ hG hF hgc k
  have hvg : IsUnitBumpAt (shiftProbe v g) y s := by
    apply Rotation.recenter (hg.shift v)
    rw [add_comm y v,dist_add_self_left]
    linarith only [hvr,hr,hδ]
  obtain ⟨u,hu,hur,huF⟩ := hc ⟨hf.hasCompactSupport,hf.nonneg⟩ hF
    ⟨hvg.hasCompactSupport,hvg.nonneg⟩ hfc k
  have h₁ := (abs_le.mp ((hsx _ _ (hf.mono hδs) hvg u hu (hur.trans (hr.trans hδs))).trans
    (mul_le_mul_of_nonneg_left hur hA.le))).1
  have h₂ := (abs_le.mp ((hty _ _ (hg.mono hδt) (hf.mono hδt) v hv (hvr.trans (hr.trans hδt))).trans
    (mul_le_mul_of_nonneg_left hvr hB.le))).1
  rw [repeated_comm μ k (shiftProbe v g),repeated_comm μ k G] at hvG
  rw [repeated_comm μ k (shiftProbe v g),repeated_comm μ k g] at h₂
  linarith only [huF,hvG,h₁,h₂]

private theorem window_perturb {p u : RealTest} {r ε : ℝ}
    (hp : IsUnitBumpAt p x r) (hu : Window u) (hε : 0 < ε) : Window (p + ε • u) :=
  ⟨hp.hasCompactSupport.add (hu.1.smul_left (f := fun _ => ε)),
    fun w => add_nonneg (hp.nonneg w) (mul_nonneg hε.le (hu.2 w))⟩

/-- A one-sided bound for any shrinking sequence, with a fixed pair of
comparison bumps at radius r. Both smoothing errors are sent to zero
before varying the chosen comparison bumps. -/
theorem limsup_le_bump (hi : HasProducts μ) (ht : Translation μ)
    (hs : Smoothing) (hc : Comparison μ) (k : ℕ) (hxy : x ≠ y)
    {f g : ℕ → RealTest} (hf : Concentrates f x) (hg : Concentrates g y)
    (hb : IsBoundedUnder (· ≥ ·) atTop (fun j => repeated μ k (f j) (g j))) :
    ∃ δ C : ℝ, 0 < δ ∧ ∀ {r : ℝ} {p q : RealTest}, 0 < r → 2*r ≤ δ →
      IsUnitBumpAt p x r → IsUnitBumpAt q y r →
      limsup (fun j => repeated μ k (f j) (g j)) atTop ≤ repeated μ k p q + C*(2*r) := by
  obtain ⟨δ,C,hδ,hcover⟩ := compare_covers ht hc k hxy
  refine ⟨δ,C,hδ,?_⟩
  intro r p q hr hrδ hp hq
  obtain ⟨u,hu,hp'⟩ := hs hr hp
  obtain ⟨v,hv,hq'⟩ := hs hr hq
  have h₀ : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto (fun ε : ℝ => repeated μ k (p + ε • u) (q + ε • v))
      (𝓝[>] 0) (𝓝 (repeated μ k p q)) := by
    simpa only [Function.comp_def,zero_smul,add_zero] using
      ((continuous_repeated_add_smul hi k p u q v).tendsto (0,0)).comp (h₀.prodMk_nhds h₀)
  refine ge_of_tendsto (hlim.add_const _) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  obtain ⟨s,hs,hf'⟩ := hp' ε hε
  obtain ⟨t,ht,hg'⟩ := hq' ε hε
  refine limsup_le_of_le hb.isCoboundedUnder_le ?_
  filter_upwards [hf.eventually_bump hδ,hg.eventually_bump hδ,hf.eventually_bump hs,
    hg.eventually_bump ht] with j hj hj' hfj hgj
  exact hcover hrδ hj hj' (window_perturb hp hu hε) (window_perturb hq hv hε)
    (hf' _ hfj) (hg' _ hgj)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split
