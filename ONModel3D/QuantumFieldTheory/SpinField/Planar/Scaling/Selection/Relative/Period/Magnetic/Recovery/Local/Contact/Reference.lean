module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Contact.Seam


/-! Calculate the contribution of the two reference legs outside fixed small spheres. Its integral is constant once the inner cutoff lies in those spheres. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Contact

open Filter MeasureTheory Set
open UniqueCFT.Rigidity.Profile (Vector)
open QFTInfra.Foundation (radius)
open Current.Multiple (norm_le_radius radius_le_norm)
open Insertion
open scoped Topology Classical

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r s t ε : ℝ} {f g : Vector → E}


variable {ι : Type} [Fintype ι] {x : ι → Vector} {d : ι → ℝ} {α : Vector → E}

theorem hard_eventually (h : Admissible x d f α) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Integrable (hard x d t f) :=
  (h.split (a := id) ⟨nhdsWithin_le_nhds,self_mem_nhdsWithin⟩).mono fun _ ht => ht.1

theorem small_cut (h : Admissible x d f α) (i : ι) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ᶠ t in 𝓝[>] (0:ℝ), Integrable (cut r (t*d i) (near x f i)) := by
  obtain ⟨s,hs,hc⟩ := h.localizes i
  have ha := Shrinks.radius (h.positive i)
  filter_upwards [self_mem_nhdsWithin,(nhdsWithin_le_nhds
    (gt_mem_nhds hs) : ∀ᶠ r in 𝓝[>] (0:ℝ), r < s)] with r hr hr'
  filter_upwards [ha.pos,ha.tendsto.eventually (gt_mem_nhds hs)] with t ht ht'
  exact cut_integrable hc hr ht hr' ht'

def outsideCut (x : ι → Vector) (r : ℝ) (f : Vector → E) (z : Vector) :=
  f z - ∑ i, hole r (z-x i) • f z

theorem split_cut (hx : Function.Injective x) (d : ι → ℝ) (r : ℝ) (f : Vector → E) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ z, hard x d t f z =
      outsideCut x r f z + ∑ i, cut r (t*d i) (near x f i) (z-x i) := by
  filter_upwards [split_holes hx d (fun _ => r) f] with t ht z
  rw [ht,outsideCut,soft]
  have he (i) : near x f i (z-x i) = f z := by rw [near,add_sub_cancel]
  simp only [adjust,he,cut,mask,sub_smul,one_smul,Finset.sum_smul,Finset.sum_sub_distrib,
    sub_add_sub_cancel]

theorem outside_eventually (h : Admissible x d f α) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ᶠ t in 𝓝[>] (0:ℝ), Integrable (hard x d t f) ∧
      (∀ i, Integrable (cut r (t*d i) (near x f i))) ∧
      (∫ z, hard x d t f z) = (∫ z, outsideCut x r f z) +
        ∑ i, ∫ z, cut r (t*d i) (near x f i) z := by
  filter_upwards [eventually_all.mpr (small_cut h)] with r hr
  filter_upwards [hard_eventually h,eventually_all.mpr hr,split_cut h.separate d r f]
    with t h₁ h₂ he
  have hi i (_ : i ∈ Finset.univ) := (h₂ i).comp_sub_right (x i)
  have ho : Integrable (outsideCut x r f) := by
    refine (h₁.sub (integrable_finsetSum _ hi)).congr (.of_forall fun z => ?_)
    rw [Pi.sub_apply,he,add_sub_cancel_right]
  refine ⟨h₁,h₂,?_⟩
  rw [funext he,integral_add ho (integrable_finsetSum _ hi),integral_finsetSum _ hi]
  exact congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => integral_sub_right_eq_self _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Contact
end
