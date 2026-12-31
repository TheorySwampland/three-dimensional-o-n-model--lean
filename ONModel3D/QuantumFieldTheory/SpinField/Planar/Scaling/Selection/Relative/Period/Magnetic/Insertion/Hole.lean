module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Difference
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Multiple.Lines
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! At sufficiently small radii the exact change from smooth to hard holes splits into independent translated annuli. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion


open Filter MeasureTheory Finset
open UniqueCFT.Rigidity.Profile (Vector Config place radialCut radialCut_cutoff radialCut_bound exterior)
open QFTInfra.Foundation (radius)
open Current.Multiple (norm_le_radius radius_le_norm)
open scoped Topology Classical

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {ε δ : ℝ}

variable {ι : Type} [Fintype ι]

def soft (x : ι → Vector) (ε : ℝ) (F : Vector → E) (z : Vector) :=
  (1 - ∑ i, radialCut (ε⁻¹ • (z - x i))) • F z

def hard (x : ι → Vector) (d : ι → ℝ) (t : ℝ) (F : Vector → E) (z : Vector) :=
  if ∀ i, t * d i < radius (z - x i) then F z else 0

def near (x : ι → Vector) (F : Vector → E) (i : ι) (z : Vector) := F (x i + z)

variable {x : ι → Vector} {d : ι → ℝ} {F : Vector → E}

theorem holes_disjoint (hx : Function.Injective x) (d : ι → ℝ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ z : Vector, ∀ i j, radius (z - x i) ≤ t * d i →
      radius (z - x j) ≤ t * d j → i = j := by
  have h (i j) : ∀ᶠ t in 𝓝[>] (0:ℝ), i ≠ j → t*d i + t*d j < ‖x i - x j‖ := by
    by_cases he : i = j
    · exact Eventually.of_forall fun _ hn => (hn he).elim
    have ht : Tendsto (fun t => t*d i + t*d j) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      simpa only [zero_mul,zero_add] using (ht.mul_const (d i)).add (ht.mul_const (d j))
    exact (ht.eventually (gt_mem_nhds (norm_pos_iff.mpr (sub_ne_zero.mpr (hx.ne he))))).mono
      (fun _ h _ => h)
  filter_upwards [eventually_all.mpr (fun i => eventually_all.mpr (h i))] with t ht z i j hi hj
  by_contra hn
  refine (ht i j hn).not_ge ?_
  have he : x i - x j = (z-x j) - (z-x i) := by abel
  rw [he,add_comm]
  exact (norm_sub_le _ _).trans (add_le_add ((norm_le_radius _).trans hj) ((norm_le_radius _).trans hi))

theorem split_holes (hx : Function.Injective x) (d : ι → ℝ) (a : ℝ → ℝ) (F : Vector → E) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ z, hard x d t F z = soft x (a t) F z +
      ∑ i, adjust (a t) (t*d i) (near x F i) (z-x i) := by
  filter_upwards [holes_disjoint hx d] with t ht z
  have he (i) : near x F i (z-x i) = F z := by rw [near,add_sub_cancel]
  simp only [adjust,he,mask,← Finset.sum_smul,soft,← add_smul,sum_sub_distrib]
  rw [sub_add_sub_cancel]
  by_cases h : ∀ i, t*d i < radius (z-x i)
  · have hh (i) := (h i).not_ge
    simp [hard,h,hole,hh]
  obtain ⟨i,hi⟩ := not_forall.mp h
  rw [hard,ite_eq_right h,sum_eq_single_of_mem i (mem_univ _)]
  · rw [hole,ite_eq_left (le_of_not_gt hi),sub_self,zero_smul]
  intro j _ hj
  rw [hole,ite_eq_right (fun he => hj (ht z j i he (le_of_not_gt hi)))]

theorem Shrinks.radius {d : ℝ} (hd : 0 < d) : Shrinks (fun t => t*d) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  refine ⟨by simpa only [zero_mul] using ht.mul_const d,?_⟩
  filter_upwards [self_mem_nhdsWithin] with _ h using mul_pos h hd

theorem adjust_eventually {a b : ℝ → ℝ} (ha : Shrinks a) (hb : Shrinks b)
    (hf : ∃ R > 0, ContinuousOn F (puncture R)) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Integrable (adjust (a t) (b t) F) := by
  obtain ⟨R,hR,hF⟩ := hf
  filter_upwards [ha.pos,hb.pos,ha.small hb hR] with t h₁ h₂ h₃ using
    adjust_local h₁ h₂ h₃ hF

theorem split_integral {a : ℝ → ℝ} (ha : Shrinks a) (hx : Function.Injective x)
    (hd : ∀ i, 0 < d i) (hf : ∀ i, ∃ R > 0, ContinuousOn (near x F i) (puncture R))
    (hi : ∀ᶠ t in 𝓝[>] (0:ℝ), Integrable (soft x t F)) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Integrable (hard x d t F) ∧
      (∫ z, hard x d t F z) = (∫ z, soft x (a t) F z) +
        ∑ i, difference (a t) (t*d i) (near x F i) := by
  have ht : Tendsto a (𝓝[>] 0) (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨ha.tendsto,ha.pos⟩
  filter_upwards [split_holes hx d a F,ht.eventually hi,eventually_all.mpr
    (fun i => adjust_eventually ha (Shrinks.radius (hd i)) (hf i))] with t hs hi h
  have hj (i) (_ : i ∈ univ) := (h i).comp_sub_right (x i)
  rw [funext hs]
  refine ⟨hi.add (integrable_finsetSum _ hj),?_⟩
  rw [integral_add hi (integrable_finsetSum _ hj),integral_finsetSum _ hj]
  exact congrArg (_ + ·) (sum_congr rfl fun i _ => integral_sub_right_eq_self _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion
end
