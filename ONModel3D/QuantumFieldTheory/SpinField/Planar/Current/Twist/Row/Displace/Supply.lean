module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Displace.Repeat
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Frame

/-! Supply the local hypotheses at a genuine first entrance. Both
quotient maps and periodic projections are allowed, and the upper
bound is needed only on the original set of endpoints. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Displace

open NonGaussian.Bridge (Entered response response_mono freeGraph)
open NonGaussian.Bridge.Prediction (region)
open NonGaussian.Height (tile enlarged)
open NonGaussian.Height.Experiment (parent)
open NonGaussian.Budget (Segment)
open Scaling.Thermal Scaling.Thermal.Length StatisticalMechanics.PhaseDiagram
open Weak (ghost)
open Arrival (place cube)
open StatisticalMechanics.PhaseDiagram.Threshold (Side Cube)

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (g : NonGaussian.Bridge.Graph I E) (q : I → ℝ)
    (loc : I → Site) (P : Site → I) (β : Band) (Z : Finset Site)

structure Context : Prop where
  nonnegative : 0 ≤ q
  rightOn : ∀ y ∈ Z, loc (P y) = y
  leftOn : ∀ i, loc i ∈ Z → P (loc i) = i
  clock : ∀ y ∈ Z, q (P y) = 1
  supports : Comparison g q P β Z

variable {g q loc P β Z} {Y : Finset Site} {s : Segment} {x j : I}
    {K : ℝ} {H : ℕ} {u : I → ℝ}

theorem Context.member (h : Context g q loc P β Z) (hY : Y ⊆ Z) (hx : x ∈ Y.image P) :
    loc x ∈ Y := by
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
  rwa [h.rightOn y (hY hy)]

theorem Context.intact (h : Context g q loc P β Z) (hY : Y ⊆ Z)
    (hc : ∀ y ∈ Y, ∀ v, tile s.v v = tile s.v y → v ∈ Y)
    (hr : ∀ y ∈ Y, region y (H*2^s.v) ⊆ Z)
    (hp : ∀ i ∈ Y, ∀ j ∈ Y, response g q (P i) (P j) ≤ 2*spinTwoPoint (XY.freeState β) (j-i))
    (hx : x ∈ Y.image P) (hu : Entered g q (parent loc K s x) j u) :
    Intact g u loc P (NonGaussian.Height.Experiment.cell loc s (Y.image P) x) β Z
      (loc x) K H s.v := by
  let T := NonGaussian.Height.Experiment.cell loc s (Y.image P) x
  have h₀ := h.member hY hx
  have h₁ (i) (hi : i ∈ T) := h.member hY (Finset.mem_filter.mp hi).1
  have h₂ (i) (hi : i ∈ T) := h.leftOn i (hY (h₁ i hi))
  have h₃ : Whole loc P T s.v (loc x) := by
    refine ⟨fun i => ?_,h₂,fun y hy => h.rightOn y (hY (hc _ h₀ y hy))⟩
    constructor
    · exact fun hi => (Finset.mem_filter.mp hi).2
    intro hi
    have hm := hc _ h₀ (loc i) hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨loc i,hm,h.leftOn _ (hY hm)⟩,hi⟩
  refine ⟨h₃,hu.nonnegative,fun i hi => hr _ (h₁ i hi),h.rightOn,?_,?_,
    h.supports.restrict (Finset.Subset.refl _) hu.decrease⟩
  · intro y hy he
    rw [hu.intact _ (by rw [parent,h.rightOn _ hy]; exact he)]
    exact h.clock y hy
  intro i hi j hj
  have he := hp _ (h₁ i hi) _ (h₁ j hj)
  rw [h₂ i hi,h₂ j hj] at he
  exact (response_mono g hu.decrease _ _).trans he


variable {N M : ℕ} {π : ↥(box N) → I} {w : Site} {S : Finset I}
    {t : ℝ} {loc' : Option I → Site}

theorem Context.identified
    (hf : Remote.Frame (Ring.identify (freeGraph (in_band β.property).1.le (box N)) π)
      π S loc w M)
    (hq : 0 ≤ q) (hQ : q ≤ 1) (hc : Linear.Clear (q ∘ π) w M) :
    Context (Ring.identify (freeGraph (in_band β.property).1.le (box N)) π)
      q loc (π ∘ place N w) β (box M) := by
  have h₀ (x : Site) (hx : x ∈ box M) : cube w M (place N w x) := by
    rwa [cube,Arrival.place_eq hc.room _ hx,add_sub_cancel_left]
  refine ⟨hq,?_,hf.recover,fun x hx => hc.intact _ (h₀ x hx),Comparison.identified π hQ hc.room⟩
  intro x hx
  rw [Function.comp_apply,hf.position _ (h₀ x hx),Arrival.place_eq hc.room _ hx,add_sub_cancel_left]

open NonGaussian (betaChi)
open NonGaussian.Threshold (betaChi_pos)

theorem Context.periodic {P : Side} {o : Cube P} {r : Cube P → ℝ} (hp : 2*M < P.val)
    (h : Fresh (ball M o) r) :
    Context (Region.graph P) r (Region.position o) (Region.place o)
      ⟨betaChi,half_le_self betaChi_pos.le,le_rfl⟩ (box M) := by
  exact ⟨h.1,fun _ hx => Region.position_place hp o hx,
    fun i _ => Region.place_position o i,fun i hi => h.2.2 _ (Region.place_mem hp o hi),
    Comparison.periodic o hp h.2.1⟩

theorem Context.erased (h : Context g q loc P β Z)
    (S : Finset I) (ht : 0 ≤ t) (v : ℝ)
    (he : ∀ i, loc' (some i) = loc i) (ho : loc' none ∉ Z) :
    Context (ghost g S ht) (Weak.erase * Source.table q v) loc' (some ∘ P) β Z := by
  rw [Source.table_erase]
  refine ⟨Source.table_nonneg h.nonnegative le_rfl,?_,?_,h.clock,
    Comparison.erased S ht rfl h.supports⟩
  · intro y hy
    rw [Function.comp_apply,he,h.rightOn y hy]
  rintro (_|i) hi
  · exact (ho hi).elim
  rw [he] at hi
  rw [he,Function.comp_apply,h.leftOn i hi]

theorem Context.erased_intact (h : Context g q loc P β Z)
    {ht : 0 ≤ t} {v : ℝ} {u' : Option I → ℝ} {x' j' : Option I}
    (he : ∀ i, loc' (some i) = loc i) (ho : loc' none ∉ Z)
    (hY : Y ⊆ Z) (hc : ∀ y ∈ Y, ∀ v, tile s.v v = tile s.v y → v ∈ Y)
    (hr : ∀ y ∈ Y, region y (H*2^s.v) ⊆ Z)
    (hp : ∀ i ∈ Y, ∀ j ∈ Y, response g q (P i) (P j) ≤ 2*spinTwoPoint (XY.freeState β) (j-i))
    (hx : x' ∈ Y.image (some ∘ P))
    (hu : Entered (ghost g S ht) (Weak.erase * Source.table q v) (parent loc' K s x') j' u') :
    Intact (ghost g S ht) u' loc' (some ∘ P)
      (NonGaussian.Height.Experiment.cell loc' s (Y.image (some ∘ P)) x') β Z (loc' x') K H s.v := by
  refine (h.erased S ht v he ho).intact hY hc hr ?_ hx hu
  intro i hi j hj
  rw [Function.comp_apply,Function.comp_apply,Source.table_erase,
    Jump.erase_response g S ht rfl]
  exact hp _ hi _ hj

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Displace
end
