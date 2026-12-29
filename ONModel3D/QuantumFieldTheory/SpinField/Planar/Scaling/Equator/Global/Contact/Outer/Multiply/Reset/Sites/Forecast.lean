module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Reset.Sites.Forecast.Kernel

/-! The joint label probability is the conditional forecast given the
actual exterior register of the two cores. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Reset

open Filter MeasureTheory Matrix UniqueCFT.Entropy
open Plane (block)
open Plane.Bridge (Config)
open Plane.Bridge.Bits (table)
open Redraw (flag)

local notation "Pattern" => UniqueCFT.Entropy.Pattern

private theorem labelProbability_sum {X Y U V Z I J : Type} [Fintype X] [Fintype Y]
    [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V] [DecidableEq I] [DecidableEq J]
    (p : Matrix ((X × U) × (Y × V)) Z ℝ) (a : X × U → I) (b : Y × V → J)
    (u : U) (v : V) (z : Z) (i : I) (j : J) :
    labelProbability p a b u v z i j =
      ∑ x, ∑ y, (p ((x,u),(y,v)) z / ringWeight p u v z) * (flag i (a (x,u)) * flag j (b (y,v))) := by
  unfold labelProbability Label.labels Label.table
  simp only [Matrix.of_apply,Redraw.mass,Redraw.fiber,Finset.sum_filter]
  simp only [Fintype.sum_prod_type,Prod.map_apply,Label.tag,Prod.mk.injEq,Finset.sum_div,ite_div,zero_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single u]
  · refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_eq_single v]
    · by_cases h : a (x,u) = i <;> by_cases h' : b (y,v) = j <;> simp [flag,h,h']
    · intro v' _ hv'
      simp [hv']
    · simp
  · intro u' _ hu'
    simp [hu']
  · simp

variable (ν : ProbabilityMeasure Config) {A B P Q R : Finset Sweep.Site}
    (ha : A ⊆ P) (hb : B ⊆ Q) (hd : Disjoint P Q) (hR : P ∪ Q ⊆ R) (k : ℕ)
    {I J : Type} [DecidableEq I] [DecidableEq J]
    (a : Entry.Head A P k → I) (b : Entry.Head B Q k → J) (i : I) (j : J)

open scoped MeasureTheory in
include hR in
theorem labelProbability_forecast :
    ν.toMeasure[(fun σ => flag i (a (Entry.head A P k σ)) * flag j (b (Entry.head B Q k σ))) |
      table (block k (R \ (A ∪ B)))] =ᵐ[ν.toMeasure]
      fun σ => labelProbability (siteTable ν ha hb hd R k) a b
        (Entry.rim A P k σ) (Entry.rim B Q k σ)
        (Entry.observe (block k R \ (block k P ∪ block k Q)) σ) i j := by
  let e := coreCoordinates ha hb hd k
  let g := recordCoordinates ha hb hd hR k
  let q := Entry.head (A ∪ B) R k
  let f (w : Entry.Head (A ∪ B) R k) :=
    flag i (a ((e w.1).1,(g w.2).1.1)) * flag j (b ((e w.1).2,(g w.2).1.2))
  have hc (σ : Config) : e (q σ).1 = (Entry.observe (block k A) σ,Entry.observe (block k B) σ) := rfl
  have hrec (σ : Config) : g (q σ).2 = ((Entry.rim A P k σ,Entry.rim B Q k σ),
      Entry.observe (block k R \ (block k P ∪ block k Q)) σ) := rfl
  have hF : (fun σ => flag i (a (Entry.head A P k σ)) * flag j (b (Entry.head B Q k σ))) = f ∘ q := by
    funext σ
    simp only [Function.comp_apply,f,hc,hrec,Entry.head]
  rw [hF,← Entry.rim_comap]
  filter_upwards [kernel_forecast ν.toMeasure (Entry.measurable_head (A ∪ B) R k) f] with σ hσ
  refine hσ.trans ?_
  let H (x : Pattern (block k (A ∪ B))) := Clamp.kernel ν.toMeasure q (q σ).2 x * f (x,(q σ).2)
  change (∑ x, H x) = _
  rw [← e.symm.sum_comp H]
  let c := g (q σ).2
  have he : (q σ).2 = g.symm c := (g.symm_apply_apply _).symm
  have hu : c.1.1 = Entry.rim A P k σ := congrArg (fun c => c.1.1) (hrec σ)
  have hv : c.1.2 = Entry.rim B Q k σ := congrArg (fun c => c.1.2) (hrec σ)
  have hz : c.2 = Entry.observe (block k R \ (block k P ∪ block k Q)) σ := congrArg Prod.snd (hrec σ)
  rw [← hu,← hv,← hz,labelProbability_sum]
  let K (x : SiteCore A B k) :=
    (siteTable ν ha hb hd R k ((x.1,c.1.1),(x.2,c.1.2)) c.2 /
      ringWeight (siteTable ν ha hb hd R k) c.1.1 c.1.2 c.2) *
        (flag i (a (x.1,c.1.1)) * flag j (b (x.2,c.1.2)))
  change (∑ x, H (e.symm x)) = ∑ x : Pattern (block k A), ∑ y : Pattern (block k B), K (x,y)
  rw [← Fintype.sum_prod_type K]
  refine Finset.sum_congr rfl fun x _ => ?_
  change Clamp.kernel ν.toMeasure q (q σ).2 (e.symm x) * f (e.symm x,(q σ).2) = _
  calc
    _ = (siteTable ν ha hb hd R k ((x.1,c.1.1),(x.2,c.1.2)) c.2 /
        ringWeight (siteTable ν ha hb hd R k) c.1.1 c.1.2 c.2) * f (e.symm x,(q σ).2) := by
      exact congrArg (· * f (e.symm x,(q σ).2)) (by
        rw [he]
        exact kernel_site_joint ν ha hb hd hR k x c)
    _ = _ := by simp only [f,K,c,e.apply_symm_apply]

theorem labelProbability_unit [Fintype I] [Fintype J]
    (u : Entry.Rim A P k) (v : Entry.Rim B Q k) (z : SiteExterior P Q R k) :
    let χ := labelProbability (siteTable ν ha hb hd R k) a b u v z i j
    0 ≤ χ ∧ χ ≤ 1 := by
  let p := siteTable ν ha hb hd R k
  have hp : ∀ w z, 0 ≤ p w z := Label.Plane.array_nonneg (Plane.data ν) _ _ _ _
  have h (x : I) (y : J) : 0 ≤ labelProbability p a b u v z x y :=
    labelProbability_nonneg hp a b u v z x y
  refine ⟨h i j,?_⟩
  refine (Finset.single_le_sum (fun y _ => h i y) (Finset.mem_univ j)).trans ?_
  refine (Finset.single_le_sum (fun x _ => Finset.sum_nonneg fun y _ => h x y) (Finset.mem_univ i)).trans ?_
  exact labelProbability_total (p := p) a b u v z

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply.Reset
end
