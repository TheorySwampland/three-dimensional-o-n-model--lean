module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward.Screen.Output
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward.Compress.Response

/-! Conditioning on both true ring spins and the white panel gives
one probability vector for each finite remote observation. Test the
vector jointly with arbitrary functions of the local spins and panel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward

open Filter MeasureTheory
open Wall (Pair vacuum)
open Wall.Separation Wall.Separation.Patch
open Equator.Window Ramp
open Ramp.White (Sample same)
open NonGaussian (betaChi)
open Recovery.Relay.Label
open Thermal.Infrared.Panel.Coupling (spins)
open UniqueCFT.Entropy (cmi)
open scoped Classical Topology

namespace Screen

variable {ν : ProbabilityMeasure Patch.Spin} {X d : ℝ} {U : Ramp.Panel}
    {A K Y : Finset Site} {t : Dual.Test Sample} {T : Type}
    [Fintype T] [MeasurableSpace T] [MeasurableSingletonClass T] {g : Patch.Spin → T}

def answer (ht : Dual.Uses same ((truth K ∪ U.read) ∪ truth Y) t.f)
    (hg : Measurable g) (hy : DependsOn g (Y : Set Site)) :
    Compress.Response (K : Set Site) (Output U) T where
  read := remote U Y t g
  measurable := remote_measurable hg
  split := remote_split Y t hg
  ring := remote_scope ht hy

variable {S : Type} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
    {b : Output U → S} {F : S → T → Reading}

private def test (b : Output U → S) (F : S → T → Reading) (i : T) (p : Sample) :=
  F (b (view U p)) i p.1

private theorem test_measurable (hb : Measurable b) (hg : Measurable g)
    (hf : ∀ s i, Measurable (F s i)) : Measurable (fun p : Sample => test b F (g p.1) p) := by
  have h : Measurable (fun q : (S × T) × Patch.Spin => F q.1.1 q.1.2 q.2) :=
    measurable_from_prod_countable_right fun j => hf j.1 j.2
  exact h.comp (((hb.comp (view_measurable U)).prodMk
    (hg.comp measurable_fst)).prodMk measurable_fst)

omit [Fintype T] [MeasurableSpace T] [MeasurableSingletonClass T]
  [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S] in
private theorem test_uses (K : Finset Site) (b : Output U → S)
    (hd : ∀ s i, DependsOn (F s i) (A : Set Site)) (i : T) :
    Dual.Uses same ((truth K ∪ U.read) ∪ truth A) (test b F i) := by
  intro p q h
  have he : view U p = view U q := view_equal fun _ hj =>
    h _ (Finset.mem_union_left _ (Finset.mem_union_right _ hj))
  unfold test
  rw [he]
  exact hd _ _ fun j hj => h _ (Finset.mem_union_right _ ((mem_truth _ _).mpr hj))

theorem prediction (hν : IsFreeBoundaryState betaChi ν)
    (hY : Disjoint Y A) (hK : Disjoint Y K) (hd : 0 < d) (hd' : d ≤ 1)
    (hc : cmi (White.H ν X) (truth Y) (truth K ∪ U.read) (truth A) ≤ d^2/8) :
    Compress.Predicts (observation ν X U) A K Y d := by
  have hD : Disjoint (truth Y) (truth K ∪ U.read) :=
    Finset.disjoint_union_right.mpr ⟨truth_disjoint hK,truth_read Y U⟩
  obtain ⟨t,ht,he⟩ := white_uniform (spins Y) hν (truth_disjoint hY) hD hd hd' hc
  intro T _ _ _ g hg hy
  let r := answer ht hg hy
  refine ⟨r,?_⟩
  intro S _ _ _ b hb F hf hs hF
  let f (p : Sample) := test b F (g p.1) p
  have hm : Measurable f := test_measurable hb hg hf
  have hu (p) : |f p| ≤ 1 := hF _ _ _
  have hU : Dual.Uses same ((truth K ∪ U.read) ∪ truth A ∪ truth Y) f := by
    intro p q h
    have hq : g p.1 = g q.1 := hy fun j hj =>
      h _ (Finset.mem_union_right _ ((mem_truth _ _).mpr hj))
    unfold f
    rw [hq]
    exact test_uses K b hs _ p q fun j hj => h j (Finset.mem_union_left _ hj)
  have h₁ := he f ⟨hm,hu⟩ hU
  have h₂ : Disjoint ((truth K ∪ U.read) ∪ truth A) (truth Y) :=
    Finset.disjoint_union_left.mpr ⟨hD.symm,(truth_disjoint hY).symm⟩
  have hv (p : Sample) :
      r.score g F (b (view U p)) (view U p,p.1) =
        (f p - (spins Y).predict t f p)/2 := by
    have hp : (spins Y).predict t f p =
        ∑ i, test b F i p * probability (spins Y) t (g ∘ Prod.fst) i p :=
      predict_select (spins Y) t (hg.comp measurable_fst) h₂ (test_uses K b hs) p
    simp_rw [remote_value ht hy] at hp
    rw [hp]
    rfl
  rw [observation,integral_map ((view_measurable U).prodMk measurable_fst).aemeasurable
    (r.joint_measurable hg hb hf).aestronglyMeasurable]
  have hi := integrable_bound (μ := White.law ν X) hm (.of_forall hu)
  have hj := integrable_bound (μ := White.law ν X) ((spins Y).measurable_predict t hm)
    (.of_forall ((spins Y).predict_bound t hm hu))
  simp_rw [hv]
  rw [integral_div,integral_sub hi hj,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact (div_le_self (abs_nonneg _) (by norm_num : (1:ℝ) ≤ 2)).trans h₁

end Screen

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Plane.Forward
end
