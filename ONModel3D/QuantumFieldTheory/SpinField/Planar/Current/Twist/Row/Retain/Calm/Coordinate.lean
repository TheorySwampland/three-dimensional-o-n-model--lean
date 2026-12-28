module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Mark.Approx
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive.AxisMean

/-!
# Labelled arrival graphs

A left inverse for the vertex labels allows an arbitrary incoming
vertex to appear in an ordered charge reading. The annulus of a
vertex then has exactly the lattice cardinality on the image of
the graph. No geometric condition is imposed on the bonds.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm

open MeasureTheory NonGaussian Bridge Bridge.Arm Bridge.Occupation Bridge.Chain
open Adaptive (axisStep axisStep_norm around good)
open Prediction (region)
open Relative.Probe (frame)
open Relative.Weak (State)
open Threshold
open Critical (mem_box_norm)
open StatisticalMechanics.PhaseDiagram XY
open Arrival

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : Arrival} {M v j : ℕ}
    {r : S.I → ℝ} {x z : S.I}

def Indexed (S : Arrival) : Prop := Function.LeftInverse S.P S.loc

def domain (S : Arrival) := Finset.univ.image S.loc

theorem in_domain (x : S.I) : S.loc x ∈ domain S := Finset.mem_image_of_mem _ (Finset.mem_univ x)

theorem frame_domain (hM : 16 ≤ M) (hs : S.Ready M v) : frame S.o v ⊆ domain S := by
  rw [← panel_image hM hs]
  exact Finset.image_mono S.loc (Finset.subset_univ _)

theorem Indexed.injective (h : Indexed S) : Function.Injective S.loc :=
  Function.LeftInverse.injective h

theorem Indexed.right (h : Indexed S) {u : Site} (hu : u ∈ domain S) :
    S.loc (S.P u) = u := by
  obtain ⟨x,_,rfl⟩ := Finset.mem_image.mp hu
  exact congrArg S.loc (h x)

theorem Indexed.in_set (h : Indexed S) {u : Site} {A : Finset S.I} (hu : u ∈ A.image S.loc) :
    S.P u ∈ A := by
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
  rwa [h x]

def state (S : Arrival) (r : S.I → ℝ) := State.ofGraph S.graph r S.P

theorem state_pair (hi : Indexed S) (x y : S.I) :
    (state S r).pair (S.loc x) (S.loc y) =
      XY.fourier S.graph.charge (S.graph.weaken r) (evaluation x / evaluation y) := by
  simp only [state,State.pair,State.ofGraph,map_div,relabel_evaluation,hi x,hi y]

theorem state_visit (hi : Indexed S) (x u b : S.I) :
    (state S r).visit (S.loc x) (S.loc u) (S.loc b) =
      XY.fourier S.graph.charge (S.graph.weaken r)
        (evaluation u * evaluation b / evaluation x ^ 2) := by
  simp only [state,State.visit,State.ofGraph,map_div,map_mul,map_pow,relabel_evaluation,hi x,hi u,hi b]
  rw [← XY.Current.fourier_inv,inv_div]

theorem response_state (hi : Indexed S) (x y : S.I) :
    response S.graph r x y =
      Real.sqrt (r x) * Real.sqrt (r y) * (state S r).pair (S.loc x) (S.loc y) := by
  rw [state_pair hi,response]

theorem pairResponse_state (hi : Indexed S) (u b x : S.I) :
    pairResponse S.graph r u b x =
      Real.sqrt (r u) * Real.sqrt (r b) * r x * (state S r).visit (S.loc x) (S.loc u) (S.loc b) := by
  rw [state_visit hi,pairResponse_eq]

theorem retract_map (hi : Indexed S) (L : List S.I) : (L.map S.loc).map S.P = L := by
  rw [List.map_map]
  exact (List.map_congr_left fun z _ => (show (S.P ∘ S.loc) z = id z from hi z)).trans (List.map_id L)

theorem read_word (hi : Indexed S) (X Y : List S.I) (u t : S.I) :
    (state S r).read (Relative.Weak.source (X.map S.loc) (Y.map S.loc) (S.loc u) (S.loc t)) =
      XY.fourier S.graph.charge (S.graph.weaken r)
        ((labels X / labels Y)^2 / (evaluation u * evaluation t)) := by
  simp only [state,State.ofGraph,Relative.Weak.source,map_div,map_mul,map_pow,relabel_evaluation,
    relabel_labels,retract_map hi,hi u,hi t]

def ring (S : Arrival) (j : ℕ) (x : S.I) : Finset S.I :=
  Finset.univ.filter fun z => (2:ℝ)^j ≤ ‖S.loc z - S.loc x‖ ∧ ‖S.loc z - S.loc x‖ ≤ 2*(2:ℝ)^j

theorem mem_ring : z ∈ ring S j x ↔
    (2:ℝ)^j ≤ ‖S.loc z - S.loc x‖ ∧ ‖S.loc z - S.loc x‖ ≤ 2*(2:ℝ)^j := by simp [ring]

theorem ring_comm : z ∈ ring S j x ↔ x ∈ ring S j z := by rw [mem_ring,mem_ring,norm_sub_rev]

theorem ring_card (hi : Indexed S) (j : ℕ) (x : S.I) :
    (ring S j x).card = (Adaptive.ring (domain S) j ⟨S.loc x,in_domain x⟩).card := by
  let f : S.I → ↥(domain S) := fun z => ⟨S.loc z,in_domain z⟩
  have hf : Function.Injective f :=
    fun _ _ he => hi.injective (congrArg Subtype.val he)
  have he : (ring S j x).image f = Adaptive.ring (domain S) j (f x) := by
    ext z
    rw [Finset.mem_image, Adaptive.mem_ring]
    change (∃ y ∈ ring S j x, f y = z) ↔
      (2:ℝ)^j ≤ ‖z.val - S.loc x‖ ∧ ‖z.val - S.loc x‖ ≤ 2*(2:ℝ)^j
    refine ⟨?_, fun hz => ?_⟩
    · rintro ⟨y,hy,rfl⟩
      rw [mem_ring] at hy
      exact hy
    · have h : f (S.P z.val) = z := Subtype.ext (hi.right z.property)
      refine ⟨S.P z.val,?_,h⟩
      rw [mem_ring,hi.right z.property]
      exact hz
  rw [← Finset.card_image_of_injective _ hf,he]

theorem ring_upper (hi : Indexed S) (j : ℕ) (x : S.I) :
    ((ring S j x).card:ℝ) ≤ 512*((2:ℝ)^j)^3 := by
  rw [ring_card hi]
  exact Adaptive.ring_upper _ _ _

theorem ring_lower (hi : Indexed S) (h : region (S.loc x) (2*2^j) ⊆ domain S) :
    ((2:ℝ)^j)^3 ≤ ((ring S j x).card:ℝ) := by
  rw [ring_card hi]
  exact Adaptive.ring_lower h

theorem ring_mass (hν : IsFreeBoundaryState betaChi ν) (hi : Indexed S) (hp : S.Bounds ν v)
    (hx : x ∈ S.panel v) (hD : ring S j x ⊆ S.panel v)
    (h : region (S.loc x) (2*2^j) ⊆ domain S) :
    ((2:ℝ)^j)^3 * axial ν (12*2^j) / 2 ≤ around S.graph (ring S j) S.q x := by
  have hz (z : S.I) (hz : z ∈ ring S j x) : axial ν (12*2^j) / 2 ≤ response S.graph S.q x z := by
    refine le_trans (div_le_div_of_nonneg_right ?_ zero_le_two) (hp.lower x hx z (hD hz))
    have h₁ := Prediction.inner_lower hν (o := S.loc x) (r := 2*2^j) (x := S.loc z) (y := S.loc x)
      (mem_box_norm.mpr ((mem_ring.mp hz).2.trans_eq (by push_cast; ring)))
      (by rw [sub_self]; exact mem_box_norm.mpr (by rw [norm_zero]; positivity))
    rwa [show 6*(2*2^j) = 12*2^j by ring] at h₁
  have hs := Finset.sum_le_sum hz
  rw [Finset.sum_const,nsmul_eq_mul] at hs
  refine le_trans ?_ hs
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (ring_lower hi h) (div_nonneg (axial_nonneg hν _) zero_le_two)

def axisWindow (S : Arrival) (j : ℕ) (x : S.I) : Finset S.I :=
  Finset.univ.filter fun z => S.loc z = S.loc x + axisStep j ∨ S.loc z = S.loc x - axisStep j

theorem mem_axis : z ∈ axisWindow S j x ↔
    S.loc z = S.loc x + axisStep j ∨ S.loc z = S.loc x - axisStep j := by simp [axisWindow]

theorem axis_symm (j : ℕ) (x z : S.I) : z ∈ axisWindow S j x → x ∈ axisWindow S j z := by
  rw [mem_axis,mem_axis]
  rintro (h | h)
  · right; rw [h]; abel
  · left; rw [h]; abel

theorem axis_subset (hi : Indexed S) (j : ℕ) (x : S.I) :
    axisWindow S j x ⊆ {S.P (S.loc x + axisStep j), S.P (S.loc x - axisStep j)} := by
  intro z hz
  rw [Finset.mem_insert,Finset.mem_singleton]
  obtain h | h := mem_axis.mp hz
  · left; rw [← h,hi z]
  · right; rw [← h,hi z]

theorem axis_card (hi : Indexed S) (j : ℕ) (x : S.I) : ((axisWindow S j x).card : ℝ) ≤ 2 := by
  exact_mod_cast (Finset.card_le_card (axis_subset hi j x)).trans (Finset.card_insert_le _ _)

theorem axis_sum (hi : Indexed S) (hp : S.loc x + axisStep j ∈ domain S)
    (hm : S.loc x - axisStep j ∈ domain S) (r : S.I → ℝ) :
    around S.graph (axisWindow S j) r x =
      response S.graph r x (S.P (S.loc x + axisStep j)) +
      response S.graph r x (S.P (S.loc x - axisStep j)) := by
  have he : axisWindow S j x = {S.P (S.loc x + axisStep j), S.P (S.loc x - axisStep j)} := by
    refine Finset.Subset.antisymm (axis_subset hi _ _) ?_
    intro z hz
    rw [mem_axis]
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact .inl (hi.right hp)
    · exact .inr (hi.right hm)
  have hn : S.P (S.loc x + axisStep j) ≠ S.P (S.loc x - axisStep j) := by
    intro h
    have h₁ := congrArg S.loc h
    rw [hi.right hp, hi.right hm] at h₁
    have h₂ := congrFun h₁ 0
    simp only [Pi.add_apply,Pi.sub_apply,axisStep,Pi.single_eq_same] at h₂
    have : (0:ℤ) < 2^j := by positivity
    linarith
  rw [around,he,Finset.sum_insert (by simpa using hn),Finset.sum_singleton]

theorem axis_around (hν : IsFreeBoundaryState betaChi ν) (hi : Indexed S)
    (hb : S.Bounds ν v) (hx : x ∈ S.panel v)
    (hp : S.loc x + axisStep j ∈ frame S.o v)
    (hm : S.loc x - axisStep j ∈ frame S.o v)
    (hs : frame S.o v ⊆ domain S) :
    axial ν (2^j) ≤ around S.graph (axisWindow S j) S.q x := by
  rw [axis_sum hi (hs hp) (hs hm)]
  have h₁ := hb.lower x hx (S.P (S.loc x + axisStep j))
    (mem_panel.mpr (by rw [hi.right (hs hp)]; exact hp))
  have h₂ := hb.lower x hx (S.P (S.loc x - axisStep j))
    (mem_panel.mpr (by rw [hi.right (hs hm)]; exact hm))
  have ha : twoPoint ν (axisStep j) = axial ν (2^j) := by simp [axisStep,axial]
  rw [hi.right (hs hp), show S.loc x - (S.loc x + axisStep j) = -(axisStep j) by abel,
    twoPoint_neg hν, ha] at h₁
  rw [hi.right (hs hm), sub_sub_cancel, ha] at h₂
  linarith only [h₁,h₂]

def axisPad (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : Arrival)
    (r : S.I → ℝ) (j : ℕ) (x : Site) : Site :=
  if axial ν (2^j) / 4 ≤ response S.graph r (S.P x) (S.P (x + axisStep j))
    then x + axisStep j else x - axisStep j

def GoodPads (ν : ProbabilityMeasure (SpinConfiguration 2)) (S : Arrival) (v : ℕ)
    (r : S.I → ℝ) (A : Finset S.I) (f : Site → Site) (j : ℕ) : Prop :=
  ∀ x ∈ A, f (S.loc x) ∈ frame S.o v ∧ ‖f (S.loc x) - S.loc x‖ = (2:ℝ)^j ∧
    axial ν (2^j) / 4 ≤ response S.graph r x (S.P (f (S.loc x)))

theorem goodPads_of_good (hν : IsFreeBoundaryState betaChi ν) (hi : Indexed S)
    (hb : S.Bounds ν v) (hs : frame S.o v ⊆ domain S) {A : Finset S.I}
    (hA : ∀ x ∈ A, x ∈ S.panel v ∧ S.loc x + axisStep j ∈ frame S.o v ∧
      S.loc x - axisStep j ∈ frame S.o v ∧ x ∈ good S.graph (axisWindow S j) S.q r) :
    GoodPads ν S v r A (axisPad ν S r j) j := by
  intro x hx
  obtain ⟨hxD,hp,hm,hg⟩ := hA x hx
  have hq := axis_around hν hi hb hxD hp hm hs
  have ht : around S.graph (axisWindow S j) S.q x ≤ 2 * around S.graph (axisWindow S j) r x := hg
  rw [axis_sum hi (hs hp) (hs hm) r] at ht
  unfold axisPad
  rw [hi x]
  split_ifs with hc
  · exact ⟨hp,by rw [add_sub_cancel_left,axisStep_norm],hc⟩
  · refine ⟨hm,by rw [sub_sub_cancel_left,norm_neg,axisStep_norm],?_⟩
    push Not at hc
    linarith only [hq,ht,hc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Calm
end
