module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Triangle.Input
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Window

/-! Convolutions with a source for plateau/spread.md, (1): a source minus its
smoothing is the lattice Laplacian of a small window. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Triangle

open Duration (Window)
open Infrared (step scalarLaplace scalarLaplace_apply)
open Ratio (IsSource)
open Ratio.Trace (slide slide_apply slide_support mem_box)

variable {p f g : Window} {a b : ℕ} {B : ℝ}

/-- The absolute sum of a window. -/
def mass (f : Window) : ℝ := f.sum fun _ t => |t|

theorem mass_eq (f : Window) : mass f = ∑ x ∈ f.support, |f x| := rfl

theorem mass_nonneg (f : Window) : 0 ≤ mass f := Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem mass_eq_sum {S : Finset Site} (hf : f.support ⊆ S) : mass f = ∑ x ∈ S, |f x| :=
  Finset.sum_subset hf fun x _ hx => by
    simp [Finsupp.notMem_support_iff.mp hx]

theorem mass_sub_le (f g : Window) : mass (f - g) ≤ mass f + mass g := by
  classical
  rw [mass_eq_sum Finsupp.support_sub, mass_eq_sum (Finset.subset_union_left (s₂ := g.support)),
    mass_eq_sum (Finset.subset_union_right (s₁ := f.support)), ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun x _ => abs_sub _ _

theorem mass_le_box {r : ℕ} (hf : f.support ⊆ box r) (hb : ∀ x, |f x| ≤ B) :
    mass f ≤ (2 * r + 1) ^ 3 * B := by
  rw [mass_eq_sum hf]
  refine (Finset.sum_le_card_nsmul _ _ B fun x _ => hb x).trans_eq ?_
  rw [nsmul_eq_mul, Pressure.box_card]
  push_cast
  ring

theorem mass_map {θ : Site → Site} (hθ : Function.Injective θ) (f : Window) :
    mass (f.mapDomain θ) = mass f := by
  classical
  rw [mass_eq, Finsupp.mapDomain_support_of_injective hθ, Finset.sum_image hθ.injOn]
  exact Finset.sum_congr rfl fun x _ => by rw [Finsupp.mapDomain_apply_of_injective hθ]

theorem mass_slide (x : Site) (f : Window) : mass (slide x f) = mass f :=
  mass_map (add_left_injective x) f

/-- The convolution of two windows. -/
def blend (p f : Window) : Window := ∑ x ∈ p.support, p x • slide x f

theorem blend_apply (p f : Window) (y : Site) :
    blend p f y = ∑ x ∈ p.support, p x * f (y - x) := by
  simp only [blend, Finsupp.finsetSum_apply, Finsupp.smul_apply, slide_apply, smul_eq_mul]

theorem blend_support (hp : p.support ⊆ box a) (hf : f.support ⊆ box b) :
    (blend p f).support ⊆ box (b + a) := by
  classical
  refine Finsupp.support_finsetSum.trans (Finset.biUnion_subset.mpr fun x hx => ?_)
  exact Finsupp.support_smul.trans (slide_support hf (hp hx))

theorem source_sum (hp : IsSource p a) : ∑ x ∈ p.support, p x = 1 := hp.total

theorem blend_le (hp : IsSource p a) (hf : ∀ x, |f x| ≤ B) (y : Site) : |blend p f y| ≤ B := by
  rw [blend_apply]
  calc _ ≤ ∑ x ∈ p.support, p x * B := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
        rw [abs_mul, abs_of_nonneg (hp.nonneg x)]
        exact mul_le_mul_of_nonneg_left (hf _) (hp.nonneg x)
    _ = B := by rw [← Finset.sum_mul, source_sum hp, one_mul]

theorem mass_sum_le {ι : Type*} (s : Finset ι) (u : ι → ℝ) (F : ι → Window) :
    mass (∑ k ∈ s, u k • F k) ≤ ∑ k ∈ s, |u k| * mass (F k) := by
  classical
  have hs : (∑ k ∈ s, u k • F k).support ⊆ s.biUnion fun k => (F k).support :=
    Finsupp.support_finsetSum.trans (Finset.biUnion_mono fun k _ => Finsupp.support_smul)
  rw [mass_eq_sum hs]
  calc _ ≤ ∑ x ∈ s.biUnion fun k => (F k).support, ∑ k ∈ s, |u k| * |F k x| := by
        refine Finset.sum_le_sum fun x _ => ?_
        rw [Finsupp.finsetSum_apply]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        rw [Finsupp.smul_apply, smul_eq_mul, abs_mul]
    _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [mass_eq_sum (Finset.subset_biUnion_of_mem (fun k => (F k).support) hk), Finset.mul_sum]

theorem mass_blend_le (hp : IsSource p a) (f : Window) : mass (blend p f) ≤ mass f := by
  refine (mass_sum_le _ _ _).trans_eq ?_
  simp only [mass_slide]
  rw [← Finset.sum_mul, Finset.sum_congr rfl fun x _ => abs_of_nonneg (hp.nonneg x),
    source_sum hp, one_mul]

theorem laplace_slide (x : Site) (f : Window) :
    slide x (scalarLaplace f) = scalarLaplace (slide x f) := by
  ext y
  simp only [slide_apply, scalarLaplace_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show y + step k - x = y - x + step k by abel, show y - step k - x = y - x - step k by abel]

theorem laplace_blend (p f : Window) :
    blend p (scalarLaplace f) = scalarLaplace (blend p f) := by
  ext y
  simp only [blend_apply, scalarLaplace_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [show y + step k - x = y - x + step k by abel, show y - step k - x = y - x - step k by abel]
  ring

theorem blend_single (p : Window) : blend p (Finsupp.single 0 1) = p := by
  classical
  ext y
  rw [blend_apply]
  have h (x : Site) : (0 = y - x) = (y = x) := propext (by rw [eq_comm, sub_eq_zero])
  simp only [Finsupp.single_apply, h]
  simp [eq_comm]

theorem blend_sub (p f g : Window) : blend p (f - g) = blend p f - blend p g := by
  ext y
  simp only [blend_apply, Finsupp.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- The part of a source that is not smooth. -/
theorem sub_blend (p f : Window) :
    p - blend p (Finsupp.single 0 1 - scalarLaplace f) = scalarLaplace (blend p f) := by
  rw [blend_sub, blend_single, laplace_blend, sub_sub_cancel]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Triangle
end
