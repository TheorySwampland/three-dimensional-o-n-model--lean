module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne.Vector.Mixed

/-!
# The unit charge of the splitting kernel on magnetic words

A conformal mixed kernel that agrees with the spins and vanishes on odd
spin words is a vector insertion. Point splitting in the measured unit
fixes its coefficient to one, so its flux rotates every enclosed spin.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne

open Critical QFTInfra.Foundation QFTInfra.CFT QFTInfra.Field.CorrelationFunction Stress
open Critical.Interaction hiding radius
open Scaling NonGaussian MeasureTheory Filter
open Stress.Geometry Matrix Multiple
open Current.Insertion (turn exchange)
open scoped ContDiff Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {G : Mixed} {K : Kernel 2} {Δ B r : ℝ}
  {n : ℕ} {x : Config 2 n} {c v p : Point 2}

/-- The words with one current and an odd number of spins vanish. -/
def EvenSpins (G : Mixed) : Prop :=
  ∀ n (l : Fin n → Fin 2) i u (x : Config 2 n),
    Function.Injective (Fin.cons u x : Config 2 (n + 1)) → _root_.Odd n → flowWord G n l i u x = 0

/-- Both ends of a short pair avoid each other and the other insertions. -/
theorem eventually_pair_injective (hv : radius v = 1)
    (hx : Function.Injective (Fin.cons p x : Config 2 (n + 1))) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, Function.Injective
      (Fin.cons (p - t • v) (Fin.cons (p + t • v) x) : Config 2 (n + 2)) := by
  have hv₀ : v ≠ 0 := by
    rintro rfl
    norm_num [radius] at hv
  obtain ⟨hp, hx'⟩ := Fin.cons_injective_iff.mp hx
  have hk : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ k, p - t • v ≠ x k ∧ p + t • v ≠ x k := by
    refine eventually_all.mpr fun k => ?_
    have hn : p ≠ x k := fun h => hp ⟨k, h.symm⟩
    have h₁ : Tendsto (fun t : ℝ => p - t • v) (𝓝[>] 0) (𝓝 p) := by
      have h : Continuous fun t : ℝ => p - t • v := by fun_prop
      simpa using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    have h₂ : Tendsto (fun t : ℝ => p + t • v) (𝓝[>] 0) (𝓝 p) := by
      have h : Continuous fun t : ℝ => p + t • v := by fun_prop
      simpa using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    exact (h₁.eventually_ne hn).and (h₂.eventually_ne hn)
  filter_upwards [hk, self_mem_nhdsWithin] with t ht h₀
  have hpos : t ≠ 0 := (show 0 < t from h₀).ne'
  refine Fin.cons_injective_iff.mpr ⟨?_, Fin.cons_injective_iff.mpr ⟨?_, hx'⟩⟩
  · rintro ⟨k, hk'⟩
    cases k using Fin.cases with
    | zero =>
      rw [Fin.cons_zero] at hk'
      have h : (2 * t) • v = 0 := by
        have h' := sub_eq_zero.mpr hk'
        rw [← h']
        module
      exact smul_ne_zero (mul_ne_zero two_ne_zero hpos) hv₀ h
    | succ k => exact (ht k).1 hk'.symm
  · rintro ⟨k, hk'⟩
    exact (ht k).2 hk'.symm

/-- A splitting kernel inherits the parity of the spins. -/
theorem evenSpins_of_splitting (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hG : ∀ n (l : Fin n → Fin 2) (x : Config 2 n), Function.Injective x →
      G n (spin ∘ l) x = K n l x) (hs : HasSingleSplitting G Δ B) : EvenSpins G := by
  intro n l i u x hx hn
  have hv : radius (axis i : Point 2) = 1 := by simp [axis, radius, Pi.single_apply]
  refine tendsto_nhds_unique (hs n (spin ∘ l) x u hx (axis i) hv) ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_pair_injective hv hx] with t ht
  have hz (a b : Fin 2) : G (n + 2) (Fin.cons (spin a) (Fin.cons (spin b) (spin ∘ l)))
      (Fin.cons (u - t • axis i) (Fin.cons (u + t • axis i) x)) = 0 := by
    have he : (Fin.cons (spin a) (Fin.cons (spin b) (spin ∘ l)) : Fin (n + 2) → Label) =
        spin ∘ (Fin.cons a (Fin.cons b l) : Fin (n + 2) → Fin 2) := by
      rw [Fin.comp_cons, Fin.comp_cons]
    rw [he, hG _ _ _ ht]
    exact Color.kernel_odd h.internal h.reconstruction.1 h.separated _
      (hn.add_even (by decide : Even 2)) _ ht
  simp only [splitPair, hz, sub_self, mul_zero]

private theorem cons_smooth : ContDiff ℝ ∞
    (fun w : Point 2 × Config 2 n => (Fin.cons w.1 w.2 : Config 2 (n + 1))) := by
  refine contDiff_pi.mpr fun k => ?_
  cases k using Fin.cases with
  | zero => exact contDiff_fst
  | succ k => exact (contDiff_apply ℝ (fun _ : Fin n => Point 2) k).comp contDiff_snd

private theorem cons_perm {α : Type} (b : α) (f : Fin n → α) (π : Equiv.Perm (Fin n)) :
    (Fin.cons b (f ∘ π) : Fin (n + 1) → α) =
      (Fin.cons b f : Fin (n + 1) → α) ∘ Equiv.Perm.decomposeFin.symm (0, π) := by
  funext i
  cases i using Fin.cases with
  | zero => simp
  | succ i => simp

/-- Every field of the vector insertion for a conformal mixed kernel. -/
theorem vectorInsertion_of_mixed (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hc : ScalarCurrentKernel.IsConformal G (fun _ => Δ))
    (hG : ∀ n (l : Fin n → Fin 2) (x : Config 2 n), Function.Injective x →
      G n (spin ∘ l) x = K n l x) (he : EvenSpins G) :
    IsVectorInsertion K Δ (flowWord G) where
  smooth n l i := (hc.correlations.smooth _ _).comp cons_smooth.contDiffOn fun _ hw => hw
  permutation n l i u x hx π := by
    unfold flowWord
    rw [← Function.comp_assoc, cons_perm, cons_perm]
    exact hc.correlations.permutation _ _ _ hx _
  similarity n l i u x hx b t ht := by
    have hs := hc.correlations.primary.similarity (n + 1) (Fin.cons (vector i) (spin ∘ l)) _ hx
      1 b t (by simp) ht
    have hl : ScalarCurrentKernel.transform (1 : Frame 2) ∘
        (Fin.cons (vector i) (spin ∘ l) : Fin (n + 1) → Label) =
        Fin.cons (vector i) (spin ∘ l) := by
      funext k
      cases k using Fin.cases with
      | zero => simp [ScalarCurrentKernel.transform, vector]
      | succ k => simp [ScalarCurrentKernel.transform, spin]
    have hp : (fun k => t • (1 : Frame 2).mulVec ((Fin.cons u x : Config 2 (n + 1)) k) + b) =
        Fin.cons (t • u + b) fun k => t • x k + b := by
      funext k
      cases k using Fin.cases <;> simp
    have hw : (∑ k, ScalarCurrentKernel.dimension (d := 2) (I := SpinVector) (A := Unit)
        (fun _ => Δ) ((Fin.cons (vector i) (spin ∘ l) : Fin (n + 1) → Label) k)) = 2 + n * Δ := by
      simp [Fin.sum_univ_succ, ScalarCurrentKernel.dimension, vector, spin]
    rw [hl, hp, hw] at hs
    exact hs
  conserved n l u x hx := by
    have hd := (hc.conserved (n + 1) (Fin.cons (vector 0) (spin ∘ l)) _ hx 0 ()).2
    simp only [Fin.update_cons_zero, Fin.cons_zero] at hd
    exact hd
  even := he
  bounded := mixed_bounded (magneticExtension_conformal hν hS h) hc hG

/-- The coefficient is minus 4π times the conformal amplitude. -/
theorem pairCharge_of_conformal (hc : ScalarCurrentKernel.IsConformal G (fun _ => Δ)) :
    HasPairCharge (flowWord G) Δ (-(4 * Real.pi) * pairAmplitude G Δ 0 1) := by
  intro a b u x y hux huy hxy i
  have ht := triple_shape (i := a) (j := b) hc ⟨hux, huy, hxy⟩ (axis i)
  have hl : flowWord G 2 ![a, b] i u ![x, y] = triple G a b u x y (axis i) := by
    unfold flowWord triple
    congr 1
    · funext k
      fin_cases k <;> rfl
  have hd : shape Δ u x y (axis i) = (inversion (x - u) i - inversion (y - u) i) /
      (radius (x - y) ^ (2 * Δ - 1) * radius (x - u) * radius (y - u)) := by
    rw [shape, dotProduct_comm]
    simp [axis]
  rw [hl, ht, pairAmplitude_eq hc, hd]
  have hπ := Real.pi_ne_zero
  field_simp

/-- A conformal mixed kernel rotates each spin with one common charge. -/
theorem charge_of_mixed (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hc : ScalarCurrentKernel.IsConformal G (fun _ => Δ))
    (hG : ∀ n (l : Fin n → Fin 2) (x : Config 2 n), Function.Injective x →
      G n (spin ∘ l) x = K n l x) (he : EvenSpins G) (l : Fin n → Fin 2)
    (hx : Function.Injective x) (ha : Avoids x c r) :
    -(3 / r) * (∫ y in {y : Point 2 | radius y < r}, ∑ i, ((radius y)⁻¹ • y) i *
      flowWord G n l i (c + r • ((radius y)⁻¹ • y)) x) =
      -(4 * Real.pi) * pairAmplitude G Δ 0 1 *
        ∑ k, if radius (x k - c) < r then turn (l k) * K n (exchange k l) x else 0 :=
  (vectorInsertion_of_mixed hν hS h hc hG he).flux hν hS h (pairCharge_of_conformal hc) l hx ha

/-- The splitting kernel in the measured unit has charge one. -/
theorem charge_of_splitting (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (hc : ScalarCurrentKernel.IsConformal G (fun _ => Δ))
    (hG : ∀ n (l : Fin n → Fin 2) (x : Config 2 n), Function.Injective x →
      G n (spin ∘ l) x = K n l x) (hs : HasSingleSplitting G Δ B) (hB : B ≠ 0)
    (h₁ : HasSpinOne (K 4) Δ B) (l : Fin n → Fin 2) (hx : Function.Injective x)
    (ha : Avoids x c r) :
    -(3 / r) * (∫ y in {y : Point 2 | radius y < r}, ∑ i, ((radius y)⁻¹ • y) i *
      flowWord G n l i (c + r • ((radius y)⁻¹ • y)) x) =
      ∑ k, if radius (x k - c) < r then turn (l k) * K n (exchange k l) x else 0 := by
  rw [charge_of_mixed hν hS h hc hG (evenSpins_of_splitting h hG hs) l hx ha,
    amplitude_of_splitting (fun l x hx => hG 4 l x hx) hc hs hB h₁]
  have hπ := Real.pi_ne_zero
  have hq : -(4 * Real.pi) * (-1 / (4 * Real.pi)) = 1 := by field_simp
  rw [hq, one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.SpinOne
end
