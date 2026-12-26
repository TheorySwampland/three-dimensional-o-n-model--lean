module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Definition
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Comparison
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Split.Polarization

/-! For a fixed snapshot every candidate in a finite cover has a common
tail of convergence. Stability bounds the repeated words and makes them
real, so polarization can be applied before varying the window shapes. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit

open Critical Collision Filter QFTInfra.Foundation
open Return (Tail)
open List (replicate)
open NonGaussian.Harmonic.Magnetic (mesh)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (shiftProbe)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2}
    {Δ : ℝ} {U : Tail} {f g : RealTest} {x y : Point 2} {k : ℕ} {b : ℝ}

theorem Snapshot.comparison (h : Snapshot ν S z μ U) : Split.Comparison μ := by
  intro r f F g hf hF hg hcover k
  obtain ⟨n, c, w, hc, hs, hw, he⟩ := hcover
  have ht (q : RealTest) : Tendsto (fun j => repeated (lawAt ν S z j) k q g)
      (U.val : Filter ℕ) (𝓝 (repeated μ k q g)) :=
    (Complex.continuous_re.tendsto _).comp (h.tendsto (replicate k q) (replicate k g))
  by_contra hn
  have hlt : ∀ᶠ j in (U.val : Filter ℕ), ∀ i : Fin n,
      repeated (lawAt ν S z j) k F g < repeated (lawAt ν S z j) k (shiftProbe (w i) f) g := by
    refine eventually_all.mpr fun i => (ht F).eventually_lt (ht _) (lt_of_not_ge fun hle => ?_)
    exact hn ⟨w i, (hw i).1, (hw i).2, hle⟩
  obtain ⟨j, hj⟩ := hlt.exists
  obtain ⟨i, hi⟩ := Split.mesh_compare h.free h.raw z (mesh j) k c w hf hF hg hc hs he
  exact (hj i).not_ge hi

theorem Snapshot.repeated_nonneg (h : Snapshot ν S z μ U) (hf : Window f) (hg : Window g)
    (k : ℕ) : 0 ≤ repeated μ k f g := by
  simpa only [repeated, table, List.map_replicate] using
    h.regular.stable.nonneg (replicate k ⟨f,hf⟩) (replicate k ⟨g,hg⟩)

theorem Snapshot.replicate_bound (h : Snapshot ν S z μ U) (hf : Window f) (hg : Window g)
    (k : ℕ) :
    (moment μ (replicate (k+1) f) (replicate (k+1) g)).re ≤
      ((k+1 : ℕ) : ℝ) * ((moment μ [f] [g]).re *
        (moment μ (replicate k f) (replicate k g)).re) := by
  let x : Label := ⟨f, hf⟩
  let y : Label := ⟨g, hg⟩
  have hm := h.regular.stable.remove x (replicate k x) (replicate (k+1) y)
  have he (j : Fin (replicate (k+1) y).length) :
      (replicate (k+1) y).eraseIdx j.val = replicate k y := by
    have hj : j.val < k+1 := by simpa only [List.length_replicate] using j.isLt
    rw [List.eraseIdx_replicate, ite_eq_left hj, Nat.add_sub_cancel]
  rw [← List.replicate_succ] at hm
  simpa only [Removal.mark, List.get_eq_getElem, List.getElem_replicate, he,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, List.length_replicate,
    nsmul_eq_mul, table, List.map_replicate, List.map_cons, List.map_nil, x, y] using hm

theorem Snapshot.repeated_le (h : Snapshot ν S z μ U) (hf : Window f) (hg : Window g)
    (k : ℕ) : repeated μ k f g ≤ (k.factorial : ℝ) * (moment μ [f] [g]).re ^ k := by
  have hb := h.regular.stable.bound (replicate k ⟨f,hf⟩) (replicate k ⟨g,hg⟩)
    (show 0 ≤ (moment μ [f] [g]).re from h.repeated_nonneg hf hg 1) (by
      intro a ha b hb
      rw [List.eq_of_mem_replicate ha, List.eq_of_mem_replicate hb]
      exact le_rfl)
  rw [h.regular.stable.norm_eq] at hb
  simpa only [repeated, table, List.map_replicate, List.length_replicate] using hb

private theorem complex_limit (h : Snapshot ν S z μ U) (hb : RepeatLimit μ k x y b)
    {f g : ℕ → RealTest} (hf : Concentrates f x) (hg : Concentrates g y) :
    Tendsto (fun j => moment μ (replicate k (f j)) (replicate k (g j)))
      atTop (𝓝 (b : ℂ)) := by
  refine (hb _ _ hf hg).ofReal.congr fun j => ?_
  simpa only [table, List.map_replicate, repeated] using
    (h.regular.stable.symmetric.real (replicate k ⟨f j, hf.window j⟩)
      (replicate k ⟨g j, hg.window j⟩)).symm

open Collision.Split.Polarization (scale_repeat normalized moment_expand)
open Collision.Split.Polarization renaming coefficient → coeff

private theorem subset_limit (h : Snapshot ν S z μ U) (hb : RepeatLimit μ k x y b)
    {f g : Fin k → ℕ → RealTest} (hf : ∀ i, Concentrates (f i) x)
    (hg : ∀ i, Concentrates (g i) y) (s t : Finset (Fin k)) :
    Tendsto (fun j => coeff s * starRingEnd ℂ (coeff t) *
      moment μ (replicate k (∑ i ∈ sᶜ, f i j)) (replicate k (∑ i ∈ tᶜ, g i j)))
      atTop (𝓝 (coeff s * (sᶜ.card : ℂ)^k *
        starRingEnd ℂ (coeff t * (tᶜ.card : ℂ)^k) * (b : ℂ))) := by
  obtain ⟨F, hF, he⟩ := Split.subset_window hf sᶜ
  obtain ⟨G, hG, hd⟩ := Split.subset_window hg tᶜ
  simp only [he, hd, scale_repeat, Complex.ofReal_natCast, map_mul, map_pow,
    Complex.conj_natCast]
  rw [mul_mul_mul_comm (coeff s) _ (starRingEnd ℂ (coeff t)), mul_assoc]
  exact ((complex_limit h hb hF hG).const_mul _).const_mul _

theorem Snapshot.mixed (h : Snapshot ν S z μ U) (hb : RepeatLimit μ k x y b) :
    MixedLimit μ k x y b := by
  intro f g hf hg
  have ht := tendsto_finsetSum Finset.univ fun s _ =>
    tendsto_finsetSum Finset.univ fun t _ => subset_limit h hb hf hg s t
  have hn : (∑ s : Finset (Fin k), ∑ t : Finset (Fin k),
      coeff s * (sᶜ.card : ℂ)^k * starRingEnd ℂ (coeff t * (tᶜ.card : ℂ)^k) *
        (b : ℂ)) = b := by
    simp only [← Finset.sum_mul, ← Finset.mul_sum, ← map_sum, normalized, map_one, one_mul]
  rw [hn] at ht
  exact ht.congr fun j => (moment_expand h.regular.products
    (fun i => f i j) (fun i => g i j)).symm

theorem Sample.comparison (h : Sample ν S z μ Δ U) : Split.Comparison μ :=
  h.snapshot.comparison

theorem Sample.repeated_nonneg (h : Sample ν S z μ Δ U) (hf : Window f) (hg : Window g)
    (k : ℕ) : 0 ≤ repeated μ k f g :=
  h.snapshot.repeated_nonneg hf hg k

theorem Sample.replicate_bound (h : Sample ν S z μ Δ U) (hf : Window f) (hg : Window g)
    (k : ℕ) :
    (moment μ (replicate (k+1) f) (replicate (k+1) g)).re ≤
      ((k+1 : ℕ) : ℝ) * ((moment μ [f] [g]).re *
        (moment μ (replicate k f) (replicate k g)).re) :=
  h.snapshot.replicate_bound hf hg k

theorem Sample.repeated_le (h : Sample ν S z μ Δ U) (hf : Window f) (hg : Window g)
    (k : ℕ) : repeated μ k f g ≤ (k.factorial : ℝ) * (moment μ [f] [g]).re ^ k :=
  h.snapshot.repeated_le hf hg k

theorem Sample.mixed (h : Sample ν S z μ Δ U) (hb : RepeatLimit μ k x y b) :
    MixedLimit μ k x y b :=
  h.snapshot.mixed hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit
