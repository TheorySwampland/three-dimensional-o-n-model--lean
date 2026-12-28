module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Replace.Transfer

/-!
# All mixed words from words with one bond

Any bond can be moved to the first slot and replaced by a pair. This
leaves two more spins and one bond less. Both kernels are linear in
every polarization, so agreement on basic labels is enough. The limits
of all mixed words are therefore the splitting kernel.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Replace

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Stress Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Response (mesh mesh_val mesh_vanishing)
open Stress.Fixed.Gap.Screen.Flow (atom atom_local BoundedPrediction)
open PointSplitting (displacement reach)
open scoped Topology
open Stress.Fixed.Construction.Displacement.Report (SingleBox)
open Lattice.Bound (IsLimit)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ} {G : Mixed}
    {i : Fin 3} {q k : ℕ}
    {H F : Mixed} {n N : ℕ} {a : ℕ → Spacing}

/-- Linearity in each spin and each current polarization. -/
structure IsMultilinear (G : Mixed) : Prop where
  spin : ∀ n (l : Fin n → Label) (x : Config 2 n), Function.Injective x → ∀ i : Fin n,
    IsLinearMap ℝ fun v : SpinVector => G n (Function.update l i (.inl v)) x
  vector : ∀ n (l : Fin n → Label) (x : Config 2 n), Function.Injective x → ∀ i : Fin n,
    IsLinearMap ℝ fun u : Point 2 => G n (Function.update l i (.inr ((), u))) x

theorem limit_multilinear (hH : IsLimit ν z a H) : IsMultilinear H :=
  ⟨fun n l x _ i => hH.spin_linear n l x i, fun n l x _ i => hH.vector_linear n l x i⟩

/-- Agreement on basic labels extends to every polarization. -/
theorem agree_of_basic (hF : IsMultilinear F) (hG : IsMultilinear G) {x : Config 2 n}
    (hx : Function.Injective x)
    (h : ∀ l : Fin n → Label, (∀ j, Basic (l j)) → F n l x = G n l x) (l : Fin n → Label) :
    F n l x = G n l x := by
  classical
  have key : ∀ s : Finset (Fin n), ∀ l : Fin n → Label, (∀ j, j ∉ s → Basic (l j)) →
      F n l x = G n l x := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact fun l hl => h l fun j => hl j (Finset.notMem_empty j)
    | insert i s hi ih =>
      intro l hl
      have hb (w : Label) (hw : Basic w) :
          F n (Function.update l i w) x = G n (Function.update l i w) x := by
        refine ih _ fun j hj => ?_
        rcases eq_or_ne j i with rfl | hji
        · rwa [Function.update_self]
        · rw [Function.update_of_ne hji]
          exact hl j fun hm => (Finset.mem_insert.mp hm).elim hji hj
      have hsum {k : ℕ} {f g : (Fin k → ℝ) → ℝ} (hf : IsLinearMap ℝ f) (hg : IsLinearMap ℝ g)
          (he : ∀ c, f (Pi.single c 1) = g (Pi.single c 1)) (v : Fin k → ℝ) : f v = g v := by
        have hfg : hf.mk' f = hg.mk' g := LinearMap.pi_ext' fun c =>
          LinearMap.ext_ring (he c)
        exact congrArg (fun T : (Fin k → ℝ) →ₗ[ℝ] ℝ => T v) hfg
      rw [← Function.update_eq_self i l]
      rcases l i with v | ⟨u, w⟩
      · exact hsum (hF.spin n l x hx i) (hG.spin n l x hx i)
          (fun c => hb (spin c) (.inl ⟨c, rfl⟩)) v
      · exact hsum (hF.vector n l x hx i) (hG.vector n l x hx i)
          (fun c => hb (vector c) (.inr ⟨c, rfl⟩)) w
  exact key Finset.univ l fun j hj => (hj (Finset.mem_univ j)).elim

/-- The number of currents in a word. -/
def currents (l : Fin n → Label) : ℕ := ∑ j, if (l j).isRight then 1 else 0

theorem currents_cons (w : Label) (l : Fin n → Label) :
    currents (Fin.cons w l : Fin (n + 1) → Label) =
      (if w.isRight then 1 else 0) + currents l := by
  simp only [currents, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

theorem currents_succAbove (l : Fin (n + 1) → Label) (j : Fin (n + 1)) :
    currents l = (if (l j).isRight then 1 else 0) + currents (l ∘ j.succAbove) := by
  simp only [currents, Fin.sum_univ_succAbove _ j, Function.comp_apply]

theorem limit_permute (hH : IsLimit ν z a H) (ha : Vanishing a) (l : Fin n → Label)
    {x : Config 2 n} (hx : Function.Injective x) (π : Equiv.Perm (Fin n)) :
    H n (l ∘ π) (x ∘ π) = H n l x := by
  have hc : Tendsto (fun k => position (a k) ∘ (Scaling.Collision.cell (a k) ∘ x)) atTop (𝓝 x) :=
    Lattice.Bound.tendsto_cell ha tendsto_const_nhds
  have hp : Tendsto (fun k => position (a k) ∘ ((Scaling.Collision.cell (a k) ∘ x) ∘ π)) atTop
      (𝓝 (x ∘ π)) :=
    tendsto_pi_nhds.mpr fun j => tendsto_pi_nhds.mp hc (π j)
  refine tendsto_nhds_unique (hH.tendsto (l ∘ π) (hx.comp π.injective) hp)
    ((hH.tendsto l hx hc).congr fun k => ?_)
  refine integral_congr_ae (.of_forall fun σ => ?_)
  exact (Equiv.prod_comp π fun j =>
    observable z (a k) (l j) ((Scaling.Collision.cell (a k) ∘ x) j) σ).symm

/-- Bring one chosen slot to the front. -/
theorem front {α : Type*} (f : Fin (n + 1) → α) (j : Fin (n + 1)) :
    f ∘ j.cycleRange.symm = Fin.cons (f j) (f ∘ j.succAbove) := by
  funext k
  refine Fin.cases ?_ (fun k => ?_) k
  · simp only [Function.comp_apply, Fin.cycleRange_symm_zero, Fin.cons_zero]
  · simp only [Function.comp_apply, Fin.cycleRange_symm_succ, Fin.cons_succ]

/-- The premises on the splitting kernel. They contain no statement about
two currents on the lattice. -/
structure Splits (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (K : Kernel 2) (Δ B : ℝ) (G : Mixed) : Prop where
  single : SingleAgrees ν z G
  magnetic : ExtendsSpin K G
  uniform : Multiple.HasUniformSplitting G Δ B
  linear : IsMultilinear G
  permutation : ∀ n (l : Fin n → Label) (x : Config 2 n), Function.Injective x →
    ∀ π : Equiv.Perm (Fin n), G n (l ∘ π) (x ∘ π) = G n l x

theorem basic_agrees (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : BoundedTwist) (hs : SingleBox ν)
    (hG : Splits ν z K Δ B G) (hH : IsLimit ν z a H) (ha : Vanishing a) :
    ∀ N n (l : Fin n → Label), (∀ j, Basic (l j)) → currents l ≤ N →
      ∀ x : Config 2 n, Function.Injective x → H n l x = G n l x := by
  intro N
  induction N with
  | zero =>
    intro n l hl hN x hx
    have hsp (j : Fin n) : ∃ c : Fin 2, l j = spin c := by
      rcases hl j with hc | ⟨i, hi⟩
      · exact hc
      · have h1 : (if (l j).isRight then 1 else 0) ≤ currents l :=
          Finset.single_le_sum (f := fun j => if (l j).isRight then 1 else 0)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        rw [hi] at h1
        exact absurd (h1.trans hN) (by simp [vector])
    choose c hc using hsp
    obtain rfl : l = spin ∘ c := funext hc
    rw [hH.magnetic hν hS h ha c hx, hG.magnetic n c x hx]
  | succ N ih =>
    intro n l hl hN x hx
    by_cases hv : ∃ j i, l j = vector i
    · obtain ⟨j, i, hj⟩ := hv
      obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := j.pos; omega⟩
      let r := l ∘ j.succAbove
      let y := x ∘ j.succAbove
      have hr : ∀ k, Basic (r k) := fun k => hl _
      have hcount : currents r ≤ N := by
        have he := currents_succAbove l j
        rw [hj] at he
        simp only [vector, Sum.isRight_inr, ite_true] at he
        change currents (l ∘ j.succAbove) ≤ N
        omega
      have hxf : x ∘ j.cycleRange.symm = Fin.cons (x j) y := front x j
      have hlf : l ∘ j.cycleRange.symm = Fin.cons (vector i) r := by rw [front l j, hj]
      have hc : Function.Injective (Fin.cons (x j) y : Config 2 (n + 1)) := by
        rw [← hxf]
        exact hx.comp (Equiv.injective _)
      rw [← limit_permute hH ha l hx j.cycleRange.symm,
        ← hG.permutation (n + 1) l x hx j.cycleRange.symm, hlf, hxf]
      obtain ⟨ρ, hρ, hlim⟩ := bond_limit hν hS h ht hs hG.single hG.magnetic hG.uniform hH ha i
        hr hc
      have hsmall : Tendsto (fun m : ℕ => ρ / (m : ℝ)) atTop (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.mpr
          ⟨tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop,
            (eventually_gt_atTop 0).mono fun m hm => div_pos hρ (by exact_mod_cast hm)⟩
      have hg := (hG.uniform.single n r y (x j) hc (axis i) (radius_axis i)).comp hsmall
      refine tendsto_nhds_unique hlim (hg.congr' ?_)
      filter_upwards [hsmall.eventually (ends_eventually hc i)] with m hm
      have hw (c d : Fin 2) := ih (n + 2) (Fin.cons (spin c) (Fin.cons (spin d) r))
        (Fin.cases (.inl ⟨c, rfl⟩) (Fin.cases (.inl ⟨d, rfl⟩) hr))
        (by rw [currents_cons, currents_cons]; simpa [spin] using hcount) _ hm
      exact (splitPair_congr (hw 0 1) (hw 1 0)).symm
    · refine ih n l hl ?_ x hx
      have h0 : currents l = 0 := Finset.sum_eq_zero fun j _ => by
        rcases hl j with ⟨c, hc⟩ | ⟨i, hi⟩
        · rw [hc]
          rfl
        · exact absurd ⟨j, i, hi⟩ hv
      omega

/-- Every lattice limit of all mixed words is the splitting kernel. -/
theorem limit_eq (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : BoundedTwist) (hs : SingleBox ν)
    (hG : Splits ν z K Δ B G) (hH : IsLimit ν z a H) (ha : Vanishing a) (l : Fin n → Label)
    {x : Config 2 n} (hx : Function.Injective x) : H n l x = G n l x :=
  agree_of_basic (limit_multilinear hH) hG.linear hx
    (fun l hl => basic_agrees hν hS h ht hs hG hH ha _ n l hl le_rfl x hx) l

/-- The bond currents and the spins converge to the splitting kernel, with
all position differences and along every range of small spacings. -/
theorem hasLatticeCorrelations (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : BoundedTwist) (hs : SingleBox ν)
    (hG : Splits ν z K Δ B G) : HasLatticeCorrelations ν (observable z) G :=
  Lattice.Bound.hasLatticeCorrelations_of_unique hν hS h ht fun _ ha _ hH _ l _ hx =>
    limit_eq hν hS h ht hs hG hH ha l hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Replace
end
