module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Tip.Piece
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.Positivity

/-! A bound on the patch may use any measurable majorant. This
allows the supporting circles and the frame used in the proof of a
pointwise comparison to be selected separately at each position. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Tip

open Set Filter MeasureTheory
open Loop (patch)
open UniqueCFT.Entropy.PulseWord.Algebra (Vacuum)
open scoped ENNReal Topology

local notation "μ" => volume.restrict patch

def Allow (f : ℝ × ℝ → ℝ≥0∞) (a : ℝ) : Prop :=
  0 ≤ a ∧ ∃ g : ℝ × ℝ → ℝ≥0∞, AEMeasurable g μ ∧ f ≤ᵐ[μ] g ∧
    (∫⁻ z, g z ∂μ) ≤ ENNReal.ofReal a

variable {f g : ℝ × ℝ → ℝ≥0∞} {a b h : ℝ}

theorem Allow.integral (hf : Allow f a) : (∫⁻ z in patch, f z) ≤ ENNReal.ofReal a := by
  obtain ⟨-,u,-,hu,hi⟩ := hf
  exact (lintegral_mono_ae hu).trans hi

theorem Allow.mono (hg : Allow g b) (h : ∀ z ∈ patch, f z ≤ g z) : Allow f b := by
  obtain ⟨hb,u,hm,hu,hi⟩ := hg
  have hs : MeasurableSet patch := measurableSet_Ioo.prod measurableSet_Ioo
  refine ⟨hb,u,hm,?_,hi⟩
  filter_upwards [ae_restrict_mem hs,hu] with z hz hz' using (h z hz).trans hz'

theorem Allow.add (hf : Allow f a) (hg : Allow g b) :
    Allow (fun z => f z + g z) (a+b) := by
  obtain ⟨ha,u,hm,hu,hi⟩ := hf
  obtain ⟨hb,v,hn,hv,hj⟩ := hg
  refine ⟨add_nonneg ha hb,fun z => u z + v z,hm.add hn,?_,?_⟩
  · filter_upwards [hu,hv] with z hz hz' using add_le_add hz hz'
  rw [lintegral_add_left' hm,ENNReal.ofReal_add ha hb]
  exact add_le_add hi hj

theorem Allow.sum {n : ℕ} {u : ℕ → ℝ × ℝ → ℝ≥0∞} {w : ℕ → ℝ}
    (h : ∀ j ∈ Finset.range n, Allow (u j) (w j)) :
    Allow (fun z => ∑ j ∈ Finset.range n, u j z) (∑ j ∈ Finset.range n, w j) := by
  induction n with
  | zero =>
    simp only [Finset.range_zero,Finset.sum_empty]
    exact ⟨le_rfl,fun _ => 0,aemeasurable_const,.of_forall fun _ => le_rfl,by simp⟩
  | succ n ih =>
    simp only [Finset.sum_range_succ]
    exact (ih fun j hj => h j (Finset.mem_range.mpr
      ((Finset.mem_range.mp hj).trans (Nat.lt_succ_self n)))).add (h n (Finset.mem_range.mpr (Nat.lt_succ_self n)))

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {ξ : H} {M : Set ℂ → VonNeumannAlgebra H}

theorem mass_of_steps (v : Vacuum ξ) (m : Seamless M) (hr : Round ξ M)
    (hh : h ∈ Ioc 0 (Real.pi/2))
    (ht : ∀ᶠ d : ℝ in 𝓝[>] 0,
      Allow (fun z => piece ξ (placed M (orbit z)) (Loop.Ratio.radius z) h d) (d*a)) :
    mass ξ M h ≤ ENNReal.ofReal (h*a) := by
  have hs : Tendsto (fun n : ℕ => h/n) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop,?_⟩
    exact (eventually_gt_atTop 0).mono fun _ hn => div_pos hh.1 (by positivity)
  obtain ⟨n,hi,hn⟩ := ((hs.eventually ht).and (eventually_gt_atTop 0)).exists
  have hp : 0 < (n:ℝ) := by positivity
  refine (mass_piece v m hr hh hn).trans
    ((mul_le_mul_of_nonneg_left hi.integral bot_le).trans_eq ?_)
  rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul hp.le,← mul_assoc,mul_div_cancel₀ h hp.ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Tip
end
