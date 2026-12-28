module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Coupling.Build
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Posterior

/-! The inverse acts on zero-mass variations. The resulting formal
coefficients and the actual errors solve the original moving equations,
so the detector readings are those of the unmodified posterior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Coupling

open Green Resolvent Real Filter Finset
open scoped Topology

open Posterior Trajectory Asymptotics

section
variable {ι E F X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {b : Base ι E F} {m : F →L[ℝ] ℝ} {u : F}

def remove (m : F →L[ℝ] ℝ) (u : F) := ContinuousLinearMap.id ℝ F - m.smulRight u

theorem remove_zero (hu : m u = 1) (x : F) : m (remove m u x) = 0 := by
  change m (x - m x • u) = 0
  rw [map_sub,map_smul,hu,smul_eq_mul,mul_one,sub_self]

theorem remove_eq {x : F} (hx : m x = 0) (u : F) : remove m u x = x := by
  change x - m x • u = x
  rw [hx,zero_smul,sub_zero]

/-- The posterior sends the constant test to itself, to all orders.
Here m is its evaluation on a signed reading. -/
structure Mass (b : Base ι E F) (m : F →L[ℝ] ℝ) : Prop where
  law : ∀ s i, m (b.law s i) = 1
  base : ∀ s i d, m (baseline (b.posterior s i) d) = m d
  higher : ∀ s i k (v : Fin (k+1) → E) d, m (b.posterior s i (k+1) v d) = 0

/-- Only the action on the signed variation is projected. The
original posterior and all readings on the law itself remain intact. -/
def restricted (b : Base ι E F) (m : F →L[ℝ] ℝ) (u : F) (s : ι) (i : ℤ) :=
  nextLayer E ((baseline (b.posterior s i)).comp (remove m u))

namespace Mass

theorem cross_zero (h : Mass b m) (s : ι) (i : ℤ) (k : ℕ)
    (v : Fin (k+2) → Layers E F) :
    m (cross (b.posterior s i) (k+1) v) = 0 := by
  let e : Fin (k+1) ⊕ Fin 1 ≃ Fin (k+2) := finSumFinEquiv.trans (finCongr rfl)
  exact h.higher s i k (fun j => (v (e (.inl j))).1.1) (v (e (.inr 0))).2.2

theorem nonlinear (h : Mass b m) (s : ι) (i : ℤ) (k : ℕ)
    (v : Fin k → Layers E F) : m (b.nonlinear s i k v).2 = 0 := by
  match k with
  | 0 => exact map_zero m
  | 1 => exact map_zero m
  | k+2 =>
    change m (b.posterior s i (k+2) (potential E F ∘ v) (b.law s (i+1)) +
      cross (b.posterior s i) (k+1) v) = 0
    rw [map_add,h.higher,h.cross_zero,add_zero]

theorem composed (h : Mass b m) (s : ι) (i : ℤ)
    (q : FormalMultilinearSeries ℝ X (Layers E F)) (k : ℕ) (v : Fin k → X) :
    m (((b.nonlinear s i).comp q k v).2) = 0 := by
  change (m.comp (ContinuousLinearMap.snd ℝ E F)) ((b.nonlinear s i).comp q k v) = _
  rw [FormalMultilinearSeries.comp,_root_.sum_apply,map_sum]
  refine sum_eq_zero fun j _ => ?_
  rw [FormalMultilinearSeries.compAlongComposition_apply]
  exact h.nonlinear _ _ _ _

theorem step (h : Mass b m) (hu : m u = 1)
    {s : ι} {i : ℤ} {z : Sequence (E × F)}
    (he : m (observation (b.currentRow s) (restricted b m u s) i z).2 = 0) :
    m (z i).2 = 0 := by
  change m (-baseline (b.posterior s i) (remove m u (z (i+1)).2) -
    (b.posterior s i 1 (fun _ => (z i).1) (b.law s (i+1)) - (z i).2)) = 0 at he
  simpa only [map_sub,map_neg,h.base,h.higher s i 0,remove_zero hu,neg_zero,zero_sub,neg_neg]
    using he

theorem restore {s : ι} {i : ℤ} {z : Sequence (E × F)}
    (hz : m (z (i+1)).2 = 0) (u : F) :
    observation (b.currentRow s) (b.nextRow s) i z =
      observation (b.currentRow s) (restricted b m u s) i z := by
  change ((z (i+1)).1, -baseline (b.posterior s i) (z (i+1)).2) -
    b.currentRow s i (z i) =
    ((z (i+1)).1, -baseline (b.posterior s i) (remove m u (z (i+1)).2)) -
    b.currentRow s i (z i)
  rw [remove_eq hz]

variable {l : Filter ι} {n : ι → ℕ} {ρ : ℝ} {D : E × F →L[ℝ] X}
    {W : ι → X × Sequence (E × F) →L[ℝ] Sequence (E × F)}
    {r : ι → FormalMultilinearSeries ℝ X (Sequence (E × F))}

/-- Every multilinear coefficient has zero mass, including on the
outermost layer where an equation is still imposed. -/
def Tangent (m : F →L[ℝ] ℝ) (l : Filter ι) (n : ι → ℕ)
    (r : ι → FormalMultilinearSeries ℝ X (Sequence (E × F))) : Prop :=
  ∀ᶠ s in l, ∀ i : ℤ, i.natAbs ≤ n s → ∀ (k : ℕ) (v : Fin k → X), m (r s k v i).2 = 0

theorem tangent (h : Mass b m) (hu : m u = 1)
    (hw : Solution l D n b.currentRow (restricted b m u) W ρ) :
    Tangent m l n (response W n b.nonlinear) := by
  filter_upwards [hw.step b.one] with s hs
  intro i hi k v
  apply h.step hu (s := s)
  rw [hs i hi k v]
  exact h.composed _ _ _ _ _

theorem Tangent.jet_zero (ht : Tangent m l n r) (k : ℕ) (y : ι → X) :
    ∀ᶠ s in l, ∀ i : ℤ, i.natAbs ≤ n s → m (jet r k y s i).2 = 0 := by
  filter_upwards [ht] with s hs
  intro i hi
  let D := (m.comp (ContinuousLinearMap.snd ℝ E F)).comp (atLayer (E × F) i)
  change D (jet r k y s) = 0
  rw [jet_eq_sum,map_sum]
  exact sum_eq_zero fun j _ => hs _ hi j (fun _ => y s)

variable {a : ι → ℝ}

theorem original (h : Mass b m) (hu : m u = 1)
    (hw : Solution l D n b.currentRow (restricted b m u) W ρ)
    (ha : PositiveScale l a) (hn : Large l a n) (i : Position l a) :
    ∀ᶠ s in l, ∀ (k : ℕ) (v : Fin k → X),
      observation (b.currentRow s) (b.nextRow s) (i.val s) (response W n b.nonlinear s k v) =
        (b.nonlinear s (i.val s)).comp (adjacent (response W n b.nonlinear s) (i.val s)) k v := by
  filter_upwards [hw.step b.one,h.tangent hu hw,hn.inside ha i,hn.inside ha (i.next ha)]
    with s hs ht hi hj
  intro k v
  have hz := ht (i.val s+1) hj k v
  exact (restore hz u).trans (hs _ hi _ _)

/-- On the error itself, undo the projection before applying the
two-sided inverse. This uses normalization of the actual reading too. -/
theorem defect_eq (h : Mass b m) (ht : Tangent m l n r)
    {p : ι → ℤ → F} (hp : ∀ i : Position l a, ∀ᶠ s in l, m (p s (i.val s)) = 1)
    (ha : PositiveScale l a) (hn : Large l a n) (u : F) (v : ι → ℤ → E) (y : ι → X)
    (k : ℕ) (i : Position l a) :
    defect l a b.currentRow b.nextRow (b.state v p) r y k i =ᶠ[l]
      defect l a b.currentRow (restricted b m u) (b.state v p) r y k i := by
  filter_upwards [hp (i.next ha),hn.inside ha (i.next ha),ht.jet_zero k y] with s hs hi hz
  let x := Trajectory.difference (b.state v p) r y k s (i.val s+1)
  have hh : m x.2 = 0 := by
    change m (p s (i.val s+1) - b.law s (i.val s+1) - (jet r k y s (i.val s+1)).2) = 0
    change m (p s (i.val s+1)) = 1 at hs
    rw [map_sub,map_sub,hs,h.law,hz (i.val s+1) hi,sub_self,sub_zero]
  have eh : b.nextRow s (i.val s) x = restricted b m u s (i.val s) x := by
    change (x.1,-baseline (b.posterior s (i.val s)) x.2) =
      (x.1,-baseline (b.posterior s (i.val s)) (remove m u x.2))
    rw [remove_eq hh]
  unfold defect size action
  rw [show b.nextRow s (i.val s) (Trajectory.difference (b.state v p) r y k s (i.val s+1)) =
    _ from eh]

end Mass

end

section

variable {ι H G X I : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter ι} {a d : ι → ℝ} {k : ℕ} {r t : I → ι → ℝ}

/-- The outer window for an estimate is fixed before the source
is tested. Equality on each fixed window therefore suffices. -/
theorem source_congr (he : ∀ i, r i =ᶠ[l] t i) (h : Estimates H G X l a k d t) :
    Estimates H G X l a k d r := by
  obtain ⟨K,hK,ρ,hρ,L,hL,hh⟩ := h
  refine ⟨K,hK,ρ,hρ,L,hL,?_⟩
  filter_upwards [hh] with N hn
  obtain ⟨j,B,hB,C,hC,δ,hd,ht⟩ := hn
  refine ⟨j,B,hB,C,hC,δ,hd,?_⟩
  filter_upwards [ht,he j] with s hs hj
  rw [hj]
  exact hs

end

variable {ι E F S U X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup U] [NormedSpace ℝ U]
    {b : Base ι E F} {l : Filter ι} {n : ι → ℕ} {m : F →L[ℝ] ℝ} {u : F}
    {A : E →L[ℝ] E} {B : E →L[ℝ] F} {C : F →L[ℝ] F}
    {D : F →L[ℝ] X} {δ a : ι → ℝ} {ρ K : ℝ}

/-- Compare with the original unprojected rows. Both the real
signed variation and every formal coefficient have mass zero. -/
theorem along {Q : E × F →L[ℝ] X} {M : Mode (current A B) (nextLayer E C) Q ρ K}
    {W : ι → X × Sequence (E × F) →L[ℝ] Sequence (E × F)}
    (hw : Solution l (reading E D) n b.currentRow (restricted b m u) W ρ)
    (hm : Mass b m) (hu : m u = 1) (hD : ∀ x, D (M.anchor x).2 = x)
    (hK : 0 < K) (hL : ‖nextLayer E C‖+‖current A B‖ ≤ K)
    (hd : Tendsto δ l (𝓝 0))
    (he : ∀ᶠ s in l, 0 ≤ δ s ∧ Close (interval (n s)) (current A B) (nextLayer E C)
      (b.currentRow s) (restricted b m u s) (δ s))
    (hg : Growth l b.nonlinear) (hU : Growth l b.posterior)
    {v : ι → ℤ → E} {p : ι → ℤ → F} {y : ι → X}
    (ha : PositiveScale l a) (hn : Large l a n) (hy : ∀ᶠ s in l, ‖y s‖ ≤ a s)
    (hv : b.Visit D l a y v p) (hp : ∀ i : Position l a, ∀ᶠ s in l, m (p s (i.val s)) = 1) :
    b.Along l a (response W n b.nonlinear) y v p := by
  have hs := hw.growth hg b.one
  have hz := response_zero b.zero W n
  have hx := b.state_input hv.potential hv.functional
  have ht := b.updates ha hU hv.potential hv.functional hv.taylor
  filter_upwards [eventually_ge_atTop 1] with k hk
  constructor
  · have hc : (fun s => reading E D (Trajectory.difference (b.state v p)
        (response W n b.nonlinear) y k s 0)) =O[l] rate a (k+1) := by
      refine IsBigO.trans ?_ ((hv.pin (k+1)).trans
        (((scale_rate ha).pow (k+1)).congr_right ?_))
      · apply IsBigO.of_bound 1
        filter_upwards [hw.center b.one y hk] with s h
        rw [one_mul,Trajectory.difference,map_sub]
        exact le_of_eq (congrArg (fun z => ‖D (p s 0 - b.law s 0) - z‖) h)
      intro s
      rw [rate_pow,one_mul,Nat.cast_add,Nat.cast_one]
    intro j
    refine source_congr (hm.defect_eq (hm.tangent hu hw) hp ha hn u v y k) ?_
    exact Posterior.tests (M := M) (D := reading E D) hD hw.positive hK hL ha hn hd he
      (small ha hy hx hs hz k) hc j
  · intro i
    exact Trajectory.equation ha hy hx hs hz hg b.one ht i (hm.original hu hw ha hn i)

theorem close {s : ι} (h : ∀ i ∈ interval (n s),
    ‖C-(baseline (b.posterior s i)).comp (remove m u)‖ +
      (‖A-first (b.forward s i)‖ + ‖B-feedback (b.posterior s i) (b.law s (i+1))‖) ≤ δ s) :
    Close (interval (n s)) (current A B) (nextLayer E C) (b.currentRow s)
      (restricted b m u s) (δ s) :=
  fun i hi => (add_le_add (next_bound E _ _) (current_bound _ _ _ _)).trans (h i hi)

/-- When the limit also preserves mass, the detector is tested only
on actual stationary signed variations. -/
theorem separates {I : X →L[ℝ] E} (hu : m u = 1)
    (hB : ∀ v, m (B v) = 0) (hC : ∀ d, m (C d) = m d)
    (hD : ∀ x d, m d = 0 → d = B (I x) + C d → D d = 0 → x = 0) :
    Separates I B (C.comp (remove m u)) D := by
  intro x d he hd
  have hz : m d = 0 := by
    conv_lhs => rw [he]
    rw [map_add,ContinuousLinearMap.comp_apply,hB,hC,remove_zero hu,add_zero]
  rw [ContinuousLinearMap.comp_apply,remove_eq hz] at he
  exact hD x d hz he hd

/-- Generate all detector coefficients from the potential splitting,
the centered posterior and the two true one-step Taylor estimates.
The normalized law is never required to be contractive. -/
theorem generate [CompleteSpace E] [CompleteSpace F] [FiniteDimensional ℝ X] [CompleteSpace X]
    {P : E →L[ℝ] X} {T : Potential S U A P ρ K}
    (h : SplitRight T) (hρ : 0 < ρ) (hm : Mass b m) (hu : m u = 1)
    (hC : ‖C.comp (remove m u)‖ < 1) (hD : Separates T.anchor B (C.comp (remove m u)) D)
    (hd : Tendsto δ l (𝓝 0))
    (he : ∀ᶠ s in l, 0 ≤ δ s ∧ ∀ i ∈ interval (n s),
      ‖C.comp (remove m u) - (baseline (b.posterior s i)).comp (remove m u)‖ +
        (‖A-first (b.forward s i)‖ + ‖B-feedback (b.posterior s i) (b.law s (i+1))‖) ≤ δ s)
    (hQ : Mild l b.law) (hT : Growth l b.forward) (hU : Growth l b.posterior) :
    ∃ r : ι → FormalMultilinearSeries ℝ X (Sequence (E × F)),
      Growth l (fun s => layer (r s)) ∧ Mass.Tangent m l n r ∧
      BoundedCoeff l (b.drift D r) ∧
      (∀ s, Path.origin (b.drift D r s) = D (b.law s 1) - D (b.law s 0)) ∧
      (∀ y : ι → X, ∀ k : ℕ, 1 ≤ k → ∀ᶠ s in l, D (jet r k y s 0).2 = y s) ∧
      ∀ (a : ι → ℝ) (y : ι → X) (v : ι → ℤ → E) (p : ι → ℤ → F),
        PositiveScale l a → Large l a n → (∀ᶠ s in l, ‖y s‖ ≤ a s) →
        b.Visit D l a y v p → (∀ i : Position l a, ∀ᶠ s in l, m (p s (i.val s)) = 1) →
        b.Along l a r y v p := by
  obtain ⟨e,γ,hγ,_,K',hK,hL,T',hh,hD'⟩ := build h hρ hC hD
  have hc : ∀ᶠ s in l, 0 ≤ δ s ∧ Close (interval (n s)) (current A B)
      (nextLayer E (C.comp (remove m u))) (b.currentRow s) (restricted b m u s) (δ s) :=
    he.mono fun _ hs => ⟨hs.1,close hs.2⟩
  obtain ⟨W,hW⟩ := Trajectory.inverse hh.modes hγ hK.le hd hc
  obtain ⟨W',hw⟩ := Posterior.detector (D := reading E D) hW hh.fixed hD' hd hc
  have hg := b.growth hQ hT hU
  have hr := hw.growth hg b.one
  exact ⟨response W' n b.nonlinear,hr,hm.tangent hu hw,Base.drift_bound hQ hr D,
    b.drift_origin D (response_zero b.zero W' n),fun y _ hk => hw.center b.one y hk,
    fun a y v p => along (M := T'.mode) (a := a) (y := y) (v := v) (p := p)
      hw hm hu hD' hK hL hd hc hg hU⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Coupling
