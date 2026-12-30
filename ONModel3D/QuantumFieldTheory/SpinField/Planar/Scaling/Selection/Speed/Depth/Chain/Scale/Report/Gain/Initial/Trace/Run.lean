module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Link
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Mask
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Trace.Charge

/-! One complete exchange between a coarse and a fine table. Each fine symbol is added once, with only its prescribed nearby observations retained in the local row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace

open Finset Meet Reference StatisticalMechanics
open Meet.Reading (project)
open UniqueCFT.Report (Law)
open scoped Classical

variable {Y : Type} {D P : Pair} {u : P.Ω → Y} {f : D.Ω → Y}

theorem Realizes.reverse (h : Realizes P D u f) (hd : Positive D) :
    Realizes D P f u where
  left g := (h.left g).symm
  right g := (h.right g).symm
  maps x hx := by
    have he := (mass_positive hd.1 (mem_image_of_mem f hx)).trans_eq (h.masses (f x)).1.symm
    by_contra hn
    have hz : mass P.atoms P.p u (f x) = 0 := sum_eq_zero fun y hy => by
      obtain ⟨hy,hy'⟩ := mem_filter.mp hy
      exact (hn (mem_image.mpr ⟨y,hy,hy'⟩)).elim
    exact (ne_of_gt he) hz

def Permits (s : Scheme) (M : Pair) : Prop :=
  ∀ P Q : Pair, Readable M P → Readable M Q → s.allowed P Q

def window (h : ℕ) (i : Site) := StatisticalMechanics.move i (box h)

theorem window_self (h : ℕ) (i : Site) : i ∈ window h i := by
  have he : (0 : Site) ∈ box h := Critical.mem_box_norm.mpr (by simp)
  simpa [window] using (mem_move i 0).mpr he

def Buffered (T S : Finset Site) (h : ℕ) : Prop := ∀ i ∈ T, window h i ⊆ S

theorem Buffered.subset {T S : Finset Site} {h : ℕ} (hg : Buffered T S h) : T ⊆ S :=
  fun i hi => hg i hi (window_self h i)

variable {A B : Type} [Fintype A] [Fintype B] [MeasurableSpace A] [MeasurableSpace B]
    [Nonempty A] [Nonempty B] {s : Scheme} {S T : Finset Site}
    {p p' : Letters A} {q q' : Letters B} {z z' : Letters (A × B)} {K : A → Law B}
    {N k h k' : ℕ} {c c' : ℝ}

def Near (M : Pair) (p p' : Letters A) (h : ℕ) :=
  ∀ i, Readable M (data p p' (window h i))

def Fees (z : Letters (A × B)) (h : ℕ) (ε : ℝ) :=
  ∀ (S U : Finset Site) (i : Site), U ⊆ S → i ∉ U → window h i ⊆ S →
    cost univ (entries z S) (shown U) (symbol i) (nearby (window h i)) ≤ ε

def SparseAt (z z' : Letters (A × B)) (h : ℕ) (T S : Finset Site)
    (u : ℝ) (k : ℕ) (c : ℝ) :=
  ∀ J : Site → Finset Site, (∀ i ∈ T, J i ⊆ T ∧ i ∉ J i) →
    risk (data z z' S) (fun x => k < ∑ i ∈ T,
      badge (data z z' S) u (shown (J i)) (symbol i) (nearby (window h i)) x) ≤ c

omit [Nonempty A] [Nonempty B] in
theorem Link.near {M : Pair} (l : Link K p z q) (r : Link K p' z' q') (hn : Near M p p' h) :
    Near M q q' h :=
  fun i => ((hn i).trans (l.read r _)).trans (l.right r _).readable

theorem risk_empty (P : Pair) (E : P.Ω → Prop) (he : ∀ x, ¬ E x) : risk P E ≤ 0 := by
  apply le_of_eq
  exact sum_eq_zero fun x hx => (he x (mem_filter.mp hx).2).elim

theorem SparseAt.full (z z' : Letters (A × B)) (h : ℕ) (T S : Finset Site) (u : ℝ) :
    SparseAt z z' h T S u T.card 0 := by
  intro J _
  apply risk_empty
  intro x he
  apply he.not_ge
  refine (sum_le_sum (g := fun _ => (1:ℕ)) fun _ _ => badge_bound ..).trans_eq ?_
  simp

omit [Nonempty B] in
private theorem start_mask (l : Link K p z q) (r : Link K p' z' q')
    (hq : Positive (data q q' S)) (hc : Built s (data q q' S) N k c) :
    Builds s (data z z' S) (shown ∅) N k c (fun _ => 0) := by
  let blank : Pattern B S → Pattern (A × B) S := fun x i => (Classical.choice inferInstance,x i)
  have he : blank ∘ (fun x : Pattern (A × B) S => Prod.snd ∘ x) = shown ∅ := by
    funext x i
    simp [blank,shown]
  have ho := ((l.right r S).reverse hq).map blank
  rw [he] at ho
  exact hc.transfer blank ho fun _ _ => le_rfl

variable [MeasurableSingletonClass A] [MeasurableSingletonClass B]

omit [Nonempty B] [MeasurableSingletonClass B] in
private theorem end_mask (l : Link K p z q) (r : Link K p' z' q') (ht : T ⊆ S)
    (ht' : Builds s (data z z' S) (shown T) N k c (fun _ => 0)) :
    Built s (data p p' T) N k c := by
  let g : Pattern (A × B) S → Pattern A T := fun x => project ht (Prod.fst ∘ x)
  have he : g ∘ shown T = g := by
    funext x i
    exact ite_eq_left i.property
  have ho : Realizes (data z z' S) (data p p' T) (g ∘ shown T) id := by
    rw [he]
    exact ((l.left r S).map (project ht)).trans (project_data p p' ht)
  exact ht'.transfer g ho fun _ _ => le_rfl

set_option maxHeartbeats 500000 in
private theorem mask_read {M : Pair} (hm : Permits s M) (hn : Near M p p' h)
    (l : Link K p z q) (r : Link K p' z' q')
    (hl : Fees z h s.tolerance) (hr : Fees z' h s.tolerance)
    (hs : Buffered T S h) {U : Finset Site} (hU : U ⊆ T) {i : Site} (hi : i ∈ T) (hu : i ∉ U) :
    CanRead s (data z z' S) (shown U) (shown (insert i U)) (symbol i) (nearby (window h i)) := by
  have hw := hs i hi
  have hi' := hs.subset hi
  have hread := (hn i).trans (l.read r (window h i))
  have ha := local_data z z' (joint_local hi' (window_self h i) U) hw
  have hb := local_data z z' (prior_local _ U) hw
  exact ⟨symbol_fresh hi' hu,hm _ _ (hread.trans ha) (hread.trans hb),
    hl S U i (hU.trans hs.subset) hu hw,hr S U i (hU.trans hs.subset) hu hw,
    ⟨put i,put_eq hi' U⟩,⟨joint (shown U) (symbol i),recover_eq hi' U⟩⟩

set_option maxHeartbeats 500000 in
theorem exchange {M : Pair} (hm : Permits s M) (hn : Near M p p' h)
    (hp : Strict p) (hp' : Strict p') (l : Link K p z q) (r : Link K p' z' q')
    (hl : Fees z h s.tolerance) (hr : Fees z' h s.tolerance)
    (hs : Buffered T S h) (hb : SparseAt z z' h T S s.level k' c')
    (hc : Built s (data q q' S) N k c) :
    Built s (data p p' T) (N+T.card) (k+k') (c+c') := by
  have hq : Positive (data q q' S) :=
    ⟨fun _ _ => l.next_strict hp _ _,fun _ _ => r.next_strict hp' _ _⟩
  have hz : Positive (data z z' S) :=
    ⟨fun _ _ => l.strict hp _ _,fun _ _ => r.strict hp' _ _⟩
  have hstart := start_mask l r hq hc
  apply end_mask l r hs.subset
  exact layer (s := s) (D := data z z' S) (T := T) (A := A)
    (Y := Pattern (A × B) S) (Z := Pattern (A × B) S)
    shown symbol (fun i => nearby (window h i)) hz
    (fun _ hU _ hi hu => mask_read hm hn l r hl hr hs hU hi hu) hb hstart

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Trace
end
