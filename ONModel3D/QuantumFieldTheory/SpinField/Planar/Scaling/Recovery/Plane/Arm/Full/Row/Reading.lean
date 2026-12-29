module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Full.Row
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Full.Weak
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Atom.Dense
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Return
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Outside.Finite.Resample
import Mathlib.Tactic.Ring

/-! The row limit of an arbitrary bounded diagonal lies in the mean-square
closure of the finite digit readings of the infinite plane. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Full

open Filter MeasureTheory StatisticalMechanics UniqueCFT.Entropy
open Scaling.Equator.Loop.Time
open Scaling.Equator.Loop.Time.Light (Index Patch mesh)
open Scaling.Equator.Loop.Time.Light.Wave (restrictBits)
open Scaling.Equator.Loop.Time.Light.Plane (Whole atom atom_dense depth depth_spec
  selected selected_subset selected_limit allowance_limit)
open Scaling.Equator.Plane (data sample word)
open Scaling.Equator.Plane.Bridge (Config)
open Scaling.Selection.Network.Eliminate.Origin.Outside (record_integral)
open Hole (Reading)
open NonGaussian (betaChi)
open scoped Topology

variable (ν : ProbabilityMeasure Config)

private def mix (b c : Reading) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : s + t = 1) : Reading where
  s := b.s ∪ c.s
  f w := s * b.f (restrictBits Finset.subset_union_left w) +
    t * c.f (restrictBits Finset.subset_union_right w)
  le_one w := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht, ← hst]
    exact add_le_add (mul_le_of_le_one_right hs (b.le_one _)) (mul_le_of_le_one_right ht (c.le_one _))

theorem lattice_convex : Convex ℝ (Set.range fun b : Reading => b.lattice ν) := by
  rintro _ ⟨b, rfl⟩ _ ⟨c, rfl⟩ s t hs ht hst
  refine ⟨mix b c s t hs ht hst, Subtype.ext (Lp.ext ?_)⟩
  change ⇑((mix b c s t hs ht hst).lattice ν).val =ᵐ[ν.toMeasure]
    ⇑(s • (b.lattice ν).val + t • (c.lattice ν).val)
  filter_upwards [(mix b c s t hs ht hst).lattice_ae ν, b.lattice_ae ν, c.lattice_ae ν,
    Lp.coeFn_add (s • (b.lattice ν).val) (t • (c.lattice ν).val),
    Lp.coeFn_smul s (b.lattice ν).val, Lp.coeFn_smul t (c.lattice ν).val] with σ hm hb hc ha hs' ht'
  rw [hm, ha, Pi.add_apply, hs', ht', Pi.smul_apply, Pi.smul_apply, hb, hc,
    Complex.real_smul, Complex.real_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    ← Complex.ofReal_add]
  rfl

theorem lattice_total :
    (Submodule.span ℂ (Set.range fun b : Reading => b.lattice ν)).topologicalClosure = ⊤ := by
  refine top_unique ((atom_dense ν).symm.trans_le (Submodule.topologicalClosure_mono
    (Submodule.span_mono ?_)))
  rintro _ ⟨s, x, rfl⟩
  let b : Reading := ⟨s, fun y => if y = x then 1 else 0, fun y => by split_ifs <;> simp⟩
  refine ⟨b, ?_⟩
  change (∑ y : UniqueCFT.Entropy.Pattern s, (((if y = x then 1 else 0 : ℝ) : ℂ)) • atom ν y) = atom ν x
  rw [Finset.sum_eq_single x (fun y _ hy => by simp [hy]) (fun h => absurd (Finset.mem_univ x) h)]
  simp

variable {ν} (hν : IsFreeBoundaryState betaChi ν) {W : Ultrafilter (ℕ × ℕ)}
    (hW : (W : Filter (ℕ × ℕ)) ≤ atTop.curry atTop) (i : ℕ)
    (f : Law.FunctionSpace) (hf : ∀ p w, |f p w| ≤ 1)

private def retained (ν : ProbabilityMeasure Config) (i : ℕ) (f : Law.FunctionSpace)
    (hf : ∀ p w, |f p w| ≤ 1) (q : ℕ × ℕ) : Reading where
  s := selected ν (i, q)
  f := average (data (sample q.1)) (selected_subset ν (i, q)) (f (i, q))
  le_one := average_le _ _ _ (hf (i, q))

private theorem retained_error (b : Reading) (q : ℕ × ℕ) (hb : b.s ⊆ selected ν (i, q)) :
    |(∑ w : Law.Words (i, q), Law.mass (i, q) w * (b.wave (i, q) w * f (i, q) w)) -
      ∫ σ, b.value σ * (retained ν i f hf q).value σ ∂ν.toMeasure| ≤
      2 * (1 / ((depth ν (i, q) : ℝ) + 1)) := by
  let T := selected ν (i, q)
  let hT := selected_subset ν (i, q)
  let μ := data (sample q.1)
  let A := average μ hT (f (i, q))
  let g (z : UniqueCFT.Entropy.Pattern T) := b.f (restrictBits hb z)
  have hsum : (∑ w : Law.Words (i, q), Law.mass (i, q) w * (b.wave (i, q) w * f (i, q) w)) =
      ∑ z : UniqueCFT.Entropy.Pattern T, UniqueCFT.Entropy.weight μ z * (g z * A z) := by
    rw [← average_test μ hT (f (i, q)) g]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Reading.wave, dite_eq_left (hb.trans hT)]
    rfl
  have hm : MeasurePreserving word ν.toMeasure (data ν).toMeasure :=
    ⟨Scaling.Equator.Plane.measurable_word, by rw [data, ProbabilityMeasure.toMeasure_map]⟩
  have hint : (∫ σ, b.value σ * (retained ν i f hf q).value σ ∂ν.toMeasure) =
      ∑ z : UniqueCFT.Entropy.Pattern T, UniqueCFT.Entropy.weight (data ν) z * (g z * A z) := by
    rw [record_integral (data ν) hm T (fun z => g z * A z)]
    rfl
  rw [hsum, hint, abs_sub_comm]
  refine (compare (data ν) μ (fun z => g z * A z) fun z => ?_).trans
    (mul_le_mul_of_nonneg_left (depth_spec ν (i, q)).2 zero_le_two)
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (b.le_one _)).trans (average_le μ hT _ (hf (i, q)) z)

include hν hW in
/-- A finite digit reading is arbitrarily close to the row limit. -/
theorem approximate {ε : ℝ} (hε : 0 < ε) :
    ∃ b : Reading, ‖b.lattice ν - limit ν W i f hf‖ < ε := by
  let c (q : ℕ × ℕ) := (retained ν i f hf q).lattice ν
  have ht (b : Reading) : Tendsto (fun q => inner ℂ (b.lattice ν) (c q)) W
      (𝓝 (inner ℂ (b.lattice ν) (limit ν W i f hf))) := by
    have hz := (along i hW (allowance_limit hν (pure i))).const_mul 2
    rw [mul_zero] at hz
    have hs := (along i hW (selected_limit hν (pure i))).eventually (eventually_ge_atTop b.s)
    have hd := squeeze_zero_norm' (a := fun q : ℕ × ℕ => 2 * (1 / ((depth ν (i, q) : ℝ) + 1)))
      (f := fun q => ((∑ w : Law.Words (i, q), Law.mass (i, q) w *
        (b.wave (i, q) w * f (i, q) w) : ℝ) : ℂ) - inner ℂ (b.lattice ν) (c q))
      (hs.mono fun q hq => by
        rw [inner_lattice, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        exact retained_error i f hf b q hq) hz
    have h := (pair i f hf hν hW b).sub hd
    rw [sub_zero] at h
    exact h.congr fun q => sub_sub_cancel _ _
  have hm := mem_closure_of_weak (lattice_total ν) c
    (fun q => (retained ν i f hf q).norm_lattice_le_one ν)
    (fun s hs => by obtain ⟨b, rfl⟩ := hs; exact ht b) (lattice_convex ν) (fun q => ⟨_, rfl⟩)
  obtain ⟨_, ⟨b, rfl⟩, hb⟩ := Metric.mem_closure_iff.mp hm ε hε
  exact ⟨b, by rwa [dist_comm, dist_eq_norm] at hb⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Full
end
