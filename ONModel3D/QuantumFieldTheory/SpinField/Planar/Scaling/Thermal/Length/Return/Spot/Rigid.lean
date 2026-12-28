module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Index

/-! The separated-position induction with cuts taken only on the
selected mesh tail. A single filter controls every lift, including
all lifts displaced to resolve projection ties. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Discrete

open Filter NonGaussian Harmonic QFTInfra.Foundation
open Harmonic.Spatial
open FirstZero.Return (Tail)
open scoped Topology

variable {ι : Type}

def Motion (U : Tail) (F : ℕ → (ι → Site) → ℝ) : Prop :=
  ∀ {α : Type*} {f : Filter α} {v : α → ℕ}, Tendsto v f (U.val : Filter ℕ) →
    ∀ {X : ι → Point 2}, Function.Injective X →
    ∀ {p : Projection} {P : ι → Prop} [DecidablePred P] {u : ℝ}, Cuts p P u X 0 →
      ∃ K : ℝ, 0 < K ∧ ∀ x : α → ι → Site, Lift f v x X →
        ∀ᶠ a in f, ∀ m : ℕ,
          |F (v a) (x a) - F (v a) (Word.splitSites p.n P (-(m:ℤ)) (x a))| ≤
            K * ((m:ℝ)/2^(v a))

universe u
variable {U : Tail} {F : ℕ → (ι → Site) → ℝ} {α : Type u} {f : Filter α} {v : α → ℕ}
    {X : ι → Point 2} {p : Projection} {P : ι → Prop} [DecidablePred P] {t : ℝ}
    {x y : α → ι → Site} {m : α → ℕ} {d : α → ℤ}

private theorem Motion.outward (h : Motion.{u} U F) (hv : Tendsto v f (U.val : Filter ℕ))
    (hi : Function.Injective X) (hc : Cuts p P t X 0) (hx : Lift f v x X)
    (hm : Tendsto (fun a => (m a : ℝ) / 2^(v a)) f (𝓝 0)) :
    Tendsto (fun a => F (v a) (x a) - F (v a) (move p P (fun a => -(m a : ℤ)) x a))
      f (𝓝 0) := by
  obtain ⟨K,_,he⟩ := h hv hi hc
  have ht := hm.const_mul K
  rw [mul_zero] at ht
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [he x hx] with a ha
  rw [Real.norm_eq_abs]
  exact ha (m a)

/-- Displacements of either sign with vanishing physical length. -/
theorem Motion.shift (h : Motion.{u} U F) (hv : Tendsto v f (U.val : Filter ℕ))
    (hi : Function.Injective X) (hc : Cuts p P t X 0) (hx : Lift f v x X)
    (hd : Tendsto (fun a => (d a : ℝ) / 2^(v a)) f (𝓝 0)) :
    Tendsto (fun a => F (v a) (x a) - F (v a) (move p P d x a)) f (𝓝 0) := by
  have hn : Tendsto (fun a => ((-d a : ℤ) : ℝ) / 2^(v a)) f (𝓝 0) := by
    simpa only [Int.cast_neg,neg_div,neg_zero] using hd.neg
  have he : move p P (fun a => -((d a).toNat : ℤ)) (move p P d x) =
      move p P (fun a => -((-d a).toNat : ℤ)) x := by
    funext a i
    by_cases hp : P i
    · simp only [move,Word.splitSites,ite_eq_left hp]
    simp only [move,Word.splitSites,ite_eq_right hp,← add_assoc,← add_smul]
    rw [show -((d a).toNat : ℤ) + d a = -((-d a).toNat : ℤ) by omega]
  have h₁ := h.outward hv hi hc hx (positive_step hn)
  have h₂ := h.outward hv hi hc (hx.still p P hd) (positive_step hd)
  rw [he] at h₂
  simpa only [sub_sub_sub_cancel_right,sub_zero] using h₁.sub h₂

variable [Fintype ι]

private theorem Motion.level [DecidableEq ι] (h : Motion.{u} U F) (hv : Tendsto v f (U.val : Filter ℕ))
    (hi : Function.Injective X) (hp : Function.Injective (p.height ∘ X)) (i : ι)
    (hx : Lift f v x X) (hd : Tendsto (fun a => (d a : ℝ) / 2^(v a)) f (𝓝 0)) :
    Tendsto (fun a => F (v a) (x a) - F (v a) (isolated i p d x a)) f (𝓝 0) := by
  obtain ⟨t,ht⟩ := level_lt p X i
  obtain ⟨s,hs⟩ := level_le p X i
  let A := fun a => p.height (X i) < p.height (X a)
  let B := fun a => p.height (X i) ≤ p.height (X a)
  have hn : Tendsto (fun a => ((-d a : ℤ) : ℝ) / 2^(v a)) f (𝓝 0) := by
    simpa only [Int.cast_neg,neg_div,neg_zero] using hd.neg
  have he : move p B (fun a => -d a) (move p A d x) = isolated i p d x := by
    funext a k
    rcases lt_trichotomy (p.height (X i)) (p.height (X k)) with hk|hk|hk
    · have hne : k ≠ i := fun eq => hk.ne (eq ▸ rfl)
      simp only [A,B,move,Word.splitSites,isolated,ite_eq_left hk,ite_eq_left hk.le,ite_eq_right hne]
    · have hik : i = k := hp hk
      subst k
      simp [A,B,move,Word.splitSites,isolated]
    · have hne : k ≠ i := fun eq => hk.ne (eq ▸ rfl)
      simp [A,B,move,Word.splitSites,isolated,hk.not_ge,hk.not_gt,hne]
  rw [← he]
  simpa only [A,B,sub_add_sub_cancel,add_zero] using
    (h.shift hv hi ht hx hd).add (h.shift hv hi hs (hx.still p A hd) hn)

/-- Replace the representatives one coordinate at a time when all three
coordinate projections separate the positions. -/
theorem Motion.regular (h : Motion.{u} U F) (hv : Tendsto v f (U.val : Filter ℕ))
    (hi : Function.Injective X) (hp : Spatial.Regular X)
    (hx : Lift f v x X) (hy : Lift f v y X) :
    Tendsto (fun a => F (v a) (x a) - F (v a) (y a)) f (𝓝 0) := by
  classical
  have ht (T : Finset (ι × Fin 3)) :
      Tendsto (fun a => F (v a) (x a) - F (v a) (mix T x y a)) f (𝓝 0) := by
    induction T using Finset.induction_on with
    | empty =>
      rw [show mix ∅ x y = x by funext a i j; simp [mix]]
      simp only [sub_self]
      exact tendsto_const_nhds
    | @insert ij T _ ih =>
      obtain ⟨i,j⟩ := ij
      rw [Spatial.update]
      have hj : Function.Injective ((axis j).height ∘ X) := fun _ _ he =>
        hp j (mul_left_cancel₀ (by norm_num : (2:ℝ) ≠ 0) he)
      have hm := hx.mix hy T
      have hd : Tendsto (fun a => ((y a i j - mix T x y a i j : ℤ) : ℝ) / 2^(v a)) f (𝓝 0) := by
        simpa only [Int.cast_sub,sub_div,sub_self] using (hy.coord i j).sub (hm.coord i j)
      simpa only [sub_add_sub_cancel,add_zero] using ih.add (h.level hv hi hj i hm hd)
  have he := ht Finset.univ
  rwa [show mix Finset.univ x y = y by funext a i j; simp [mix]] at he

omit [Fintype ι] in
private theorem Motion.pass (h : Motion.{u} U F) (hv : Tendsto v f (U.val : Filter ℕ))
    (hi : Function.Injective X) {p : Projection} {P : ι → Prop} [DecidablePred P] {t : ℝ}
    (hc : Cuts p P t X 0)
    (hr : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ x y, Lift f v x (displaced p P (-s) X) →
      Lift f v y (displaced p P (-s) X) →
      Tendsto (fun a => F (v a) (x a) - F (v a) (y a)) f (𝓝 0))
    (hx : Lift f v x X) (hy : Lift f v y X) :
    Tendsto (fun a => F (v a) (x a) - F (v a) (y a)) f (𝓝 0) := by
  obtain ⟨K,hK,hcost⟩ := h hv hi hc
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨s,hs,he,hR⟩ := ((show ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < s from self_mem_nhdsWithin).and
    (((eventually_lt_nhds (by positivity : 0 < ε / (4*K))).filter_mono
      nhdsWithin_le_nhds).and hr)).exists
  have hsmall := (lt_div_iff₀ (by positivity : 0 < 4*K)).mp he
  let m (a : α) := ⌊s * 2^(v a)⌋₊
  let shift (z : α → ι → Site) := move p P (fun a => -(m a : ℤ)) z
  have hd := floor_limit (hv.mono_right U.property) hs
  have ht := hR (shift x) (shift y) (hx.move p P hd) (hy.move p P hd)
  rw [Metric.tendsto_nhds] at ht
  filter_upwards [hcost x hx,hcost y hy,ht (ε/2) (by positivity)] with a h₁ h₂ h₃
  have hstep : K * ((m a : ℝ) / 2^(v a)) ≤ K*s := mul_le_mul_of_nonneg_left
    ((div_le_iff₀ (by positivity)).mpr (Nat.floor_le (by positivity))) hK.le
  have hx' : |F (v a) (x a) - F (v a) (shift x a)| ≤ K*s := (h₁ (m a)).trans hstep
  have hy' : |F (v a) (y a) - F (v a) (shift y a)| ≤ K*s := (h₂ (m a)).trans hstep
  rw [Real.dist_eq,sub_zero,abs_lt] at h₃ ⊢
  rw [abs_le] at hx' hy'
  constructor <;> linarith only [h₃,hx',hy',hsmall]

/-- Any two lifts of the same configuration of distinct physical points
give asymptotically equal readings. No hypothesis on a charged
normalization or on convergence of either reading is needed. -/
theorem Motion.rigid (h : Motion.{u} U F) (hv : Tendsto v f (U.val : Filter ℕ))
    (hi : Function.Injective X) (hx : Lift f v x X) (hy : Lift f v y X) :
    Tendsto (fun a => F (v a) (x a) - F (v a) (y a)) f (𝓝 0) := by
  let Q (Y : ι → Point 2) := Function.Injective Y → ∀ x y,
    Lift f v x Y → Lift f v y Y → Tendsto (fun a => F (v a) (x a) - F (v a) (y a)) f (𝓝 0)
  suffices hQ : Q X from hQ hi x y hx hy
  refine WellFounded.induction (C := Q)
    (measure fun Y : ι → Point 2 => (equalities Y).card).wf X ?_
  intro Y ih hin a b ha hb
  by_cases hreg : Spatial.Regular Y
  · exact h.regular hv hin hreg ha hb
  obtain ⟨p,P,hP,t,hc,hr⟩ := reduce hin hreg
  exact h.pass hv hin hc (hr.mono fun _ hs => ih _ hs.2 hs.1) ha hb


theorem Motion.uniform (h : Motion.{0} U F) (hi : Function.Injective X) {ε : ℝ} (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ k : ℕ in (U.val : Filter ℕ), ∀ x : ι → Site,
      (∀ i, dist (point k (x i)) (X i) ≤ δ) → |F k x - F k (index k ∘ X)| ≤ ε := by
  let v : ℕ × (ι → Site) → ℕ := Prod.fst
  let p (a : ℕ × (ι → Site)) := point a.1 ∘ a.2
  let l := comap v (U.val : Filter ℕ) ⊓ comap p (𝓝 X)
  have hv : Tendsto v l (U.val : Filter ℕ) := tendsto_comap.mono_left inf_le_left
  have hp : Tendsto p l (𝓝 X) := tendsto_comap.mono_left inf_le_right
  have hl : Lift l v Prod.snd X := tendsto_pi_nhds.mp hp
  have ht := h.rigid hv hi hl (lift_index (hv.mono_right U.property) X)
  have hb := ((basis_sets (U.val : Filter ℕ)).comap v).inf
    ((Metric.nhds_basis_closedBall (x := X)).comap p)
  obtain ⟨⟨s,δ⟩,⟨hs,hδ⟩,hh⟩ := hb.eventually_iff.mp (Metric.tendsto_nhds.mp ht ε he)
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hs] with n hn x hx
  have hm : p (n,x) ∈ Metric.closedBall X δ :=
    Metric.mem_closedBall.mpr ((dist_pi_le_iff hδ.le).mpr hx)
  have hh' := hh (x := (n,x)) ⟨hn,hm⟩
  rw [Real.dist_eq,sub_zero] at hh'
  exact hh'.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Discrete
