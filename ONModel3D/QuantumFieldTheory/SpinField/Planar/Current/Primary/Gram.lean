module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Primary.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Primary.Transport

/-!
# Reflection positivity of the mixed kernel

Expand every polarization in spin components and coordinate currents.
Each word then becomes a finite combination of words along unit
vectors, for which the pairs give a nonnegative form.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Primary

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Scaling NonGaussian MeasureTheory QFTInfra.Field.CorrelationFunction
open Multiple
open Function Filter
open scoped Topology
open Stress.Conservation (frame_time frame_twice)
open ScalarCurrentKernel (transform)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S₀ : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ}
    {C S : Type} [Fintype C] [Fintype S] [DecidableEq C] {n : ℕ}

/-- The label of a symbol. -/
def symbol : Symbol → Label
  | .inl c => spin c
  | .inr i => vector i

theorem symbol_basic (b : Symbol) : Basic (symbol b) := by
  rcases b with c | i
  · exact .inl ⟨c, rfl⟩
  · exact .inr ⟨i, rfl⟩

theorem component_symbol (a b : Symbol) : component (symbol a) b = if b = a then 1 else 0 := by
  rcases a with a | i
  · exact component_spin a b
  · rcases b with b | j
    · simp [Multiple.component, symbol, vector]
    · simp [Multiple.component, symbol, vector, axis, Pi.single_apply]

/-- Expansion of a multilinear function of the labels. -/
theorem Multi.expand {f : (Fin n → Label) → ℝ} (hf : Multi f) (l : Fin n → Label) :
    f l = ∑ b : Fin n → Symbol, (∏ j, component (l j) (b j)) * f (symbol ∘ b) := by
  refine hf.ext (multi_sum fun b => f (symbol ∘ b)) (fun l hl => ?_) l
  have hs (j : Fin n) : ∃ a, l j = symbol a := by
    rcases hl j with ⟨c, hc⟩ | ⟨i, hi⟩
    · exact ⟨.inl c, hc⟩
    · exact ⟨.inr i, hi⟩
  choose a ha using hs
  obtain rfl : l = symbol ∘ a := funext ha
  rw [Finset.sum_eq_single a]
  · simp [component_symbol]
  · intro b _ hb
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hb
    rw [Finset.prod_eq_zero (Finset.mem_univ j), zero_mul]
    rw [Function.comp_apply, component_symbol, ite_eq_right hj]
  · exact fun h => (h (Finset.mem_univ a)).elim

variable {m : ℕ}

theorem Multi.left {f : (Fin (m + n) → Label) → ℝ} (hf : Multi f) (r : Fin n → Label) :
    Multi fun l => f (Fin.append l r) := by
  have he (l : Fin m → Label) (i : Fin m) (w : Label) :
      Fin.append (update l i w) r = update (Fin.append l r) (Fin.castAdd n i) w := by
    funext k
    cases k using Fin.addCases with
    | left k => rcases eq_or_ne k i with rfl | hk <;> simp [*]
    | right k =>
      have hk : Fin.natAdd m k ≠ Fin.castAdd n i := fun h => by
        have := congrArg Fin.val h
        simp only [Fin.val_natAdd, Fin.val_castAdd] at this
        omega
      rw [update_of_ne hk, Fin.append_right, Fin.append_right]
  exact ⟨fun l i => by simpa only [he] using hf.spin_linear (Fin.append l r) (Fin.castAdd n i),
    fun l i => by simpa only [he] using hf.vector_linear (Fin.append l r) (Fin.castAdd n i)⟩

theorem Multi.right {f : (Fin (m + n) → Label) → ℝ} (hf : Multi f) (r : Fin m → Label) :
    Multi fun l => f (Fin.append r l) := by
  have he (l : Fin n → Label) (i : Fin n) (w : Label) :
      Fin.append r (update l i w) = update (Fin.append r l) (Fin.natAdd m i) w := by
    funext k
    cases k using Fin.addCases with
    | left k =>
      have hk : Fin.castAdd n k ≠ Fin.natAdd m i := fun h => by
        have := congrArg Fin.val h
        simp only [Fin.val_natAdd, Fin.val_castAdd] at this
        omega
      rw [update_of_ne hk, Fin.append_left, Fin.append_left]
    | right k => rcases eq_or_ne k i with rfl | hk <;> simp [*]
  exact ⟨fun l i => by simpa only [he] using hf.spin_linear (Fin.append r l) (Fin.natAdd m i),
    fun l i => by simpa only [he] using hf.vector_linear (Fin.append r l) (Fin.natAdd m i)⟩

/-- The words over basic labels, listed as currents and spins. -/
def listed (b : Fin n → Symbol) (x : Config 2 n) (hx : Injective x) (hp : ∀ i, 0 < x i 0) :
    PairWord :=
  let hl := exists_listing fun j => (symbol_basic (b j)).unital
  { C := Vectors (symbol ∘ b)
    S := Spins (symbol ∘ b)
    v := hl.choose
    t := hl.choose_spec.choose
    x := x ∘ listing (symbol ∘ b)
    unit := hl.choose_spec.choose_spec.1
    distinct := hx.comp (Equiv.injective _)
    positive := fun _ => hp _ }

theorem listed_vector (b : Fin n → Symbol) (x : Config 2 n) (hx : Injective x)
    (hp : ∀ i, 0 < x i 0) (c : (listed b x hx hp).C) :
    symbol (b (listing (symbol ∘ b) (.inl c))) = .inr ((), (listed b x hx hp).v c) :=
  (exists_listing fun j => (symbol_basic (b j)).unital).choose_spec.choose_spec.2.1 c

theorem listed_spin (b : Fin n → Symbol) (x : Config 2 n) (hx : Injective x)
    (hp : ∀ i, 0 < x i 0) (s : (listed b x hx hp).S) :
    symbol (b (listing (symbol ∘ b) (.inr s))) = spin ((listed b x hx hp).t s) :=
  (exists_listing fun j => (symbol_basic (b j)).unital).choose_spec.choose_spec.2.2 s

theorem pairing_listed (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S₀)
    (h : IsConformalScalingLimit ν S₀ z μ M W K Δ) (ht : Current.BoundedTwist) (B : ℝ)
    (b : Fin m → Symbol) (b' : Fin n → Symbol) {x : Config 2 m} {y : Config 2 n}
    (hx : Injective x) (hy : Injective y) (hp : ∀ i, 0 < x i 0) (hp' : ∀ i, 0 < y i 0) :
    kernel K Δ B (m + n)
        (Fin.append (transform Stress.Conservation.frame ∘ symbol ∘ b) (symbol ∘ b'))
        (Fin.append (Stress.Conservation.frame.mulVec ∘ x) y) =
      Primary.mirrored (listed b x hx hp) (listed b' y hy hp') K Δ B := by
  let θ := Stress.Conservation.frame
  let u := listed b x hx hp
  let w := listed b' y hy hp'
  have hθ : θ.transpose * θ = 1 := Stress.Conservation.frame_orthogonal
  let e : (u.C ⊕ w.C) ⊕ (u.S ⊕ w.S) ≃ Fin (m + n) :=
    (Equiv.sumSumSumComm u.C w.C u.S w.S).trans
      ((Equiv.sumCongr (listing (symbol ∘ b)) (listing (symbol ∘ b'))).trans finSumFinEquiv)
  have hd : Injective (Fin.append (θ.mulVec ∘ x) y) := by
    have hm := (mirror_injective hx hy hp hp').comp finSumFinEquiv.symm.injective
    convert hm using 1
    funext k
    cases k using Fin.addCases <;> simp [θ]
  rw [kernel_eq hν hS h ht B e (u := joinVector u w) ?_ (joinSpin u w) ?_ ?_ hd]
  · unfold Primary.mirrored
    congr 1
    funext k
    rcases k with (k | k) | k | k
    · exact Fin.append_left (θ.mulVec ∘ x) y _
    · exact Fin.append_right (θ.mulVec ∘ x) y _
    · exact Fin.append_left (θ.mulVec ∘ x) y _
    · exact Fin.append_right (θ.mulVec ∘ x) y _
  · rintro (c | c)
    · exact (Stress.Geometry.radius_mulVec hθ _).trans (u.unit c)
    · exact w.unit c
  · rintro (c | c)
    · exact (Fin.append_left (transform θ ∘ symbol ∘ b) (symbol ∘ b') _).trans
        (congrArg (transform θ) (listed_vector b x hx hp c))
    · exact (Fin.append_right (transform θ ∘ symbol ∘ b) (symbol ∘ b') _).trans
        (listed_vector b' y hy hp' c)
  · rintro (s | s)
    · exact (Fin.append_left (transform θ ∘ symbol ∘ b) (symbol ∘ b') _).trans
        (congrArg (transform θ) (listed_spin b x hx hp s))
    · exact (Fin.append_right (transform θ ∘ symbol ∘ b) (symbol ∘ b') _).trans
        (listed_spin b' y hy hp' s)

/-- Positivity for all combinations of words with any polarizations. -/
theorem kernel_positive (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S₀)
    (h : IsConformalScalingLimit ν S₀ z μ M W K Δ) (ht : Current.BoundedTwist) (B : ℝ) :
    SeparatedKernel.IsReflectionPositive (kernel K Δ B)
      (reflection (axis (0 : Axis 2))).mulVec (transform (reflection (axis (0 : Axis 2)))) := by
  intro N w c
  let coefficient (i : Fin N) (b : Fin (w i).length → Symbol) := ∏ k, component ((w i).label k) (b k)
  have he (i j : Fin N) : SeparatedKernel.reflectedPairing (kernel K Δ B)
      (reflection (axis (0 : Axis 2))).mulVec (transform (reflection (axis (0 : Axis 2))))
      (w i) (w j) = ∑ b : Fin (w i).length → Symbol, ∑ b' : Fin (w j).length → Symbol,
        coefficient i b * coefficient j b' *
          Primary.mirrored (listed b (w i).point (w i).distinct (w i).positive)
            (listed b' (w j).point (w j).distinct (w j).positive) K Δ B := by
    let x := Fin.append (Stress.Conservation.frame.mulVec ∘ (w i).point) (w j).point
    have h₁ := ((kernel_multi K Δ B x).left (w j).label).turn
      (fun _ => Stress.Conservation.frame)
    refine (h₁.expand (w i).label).trans (Finset.sum_congr rfl fun b _ => ?_)
    have h₂ := (kernel_multi K Δ B x).right
      (transform Stress.Conservation.frame ∘ symbol ∘ b)
    refine (congrArg (_ * ·) (h₂.expand (w j).label)).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b' _ => ?_
    rw [pairing_listed hν hS h ht B b b' (w i).distinct (w j).distinct (w i).positive
      (w j).positive, ← mul_assoc]
  have hp := mirrored_positive hν hS h ht B (J := Σ i : Fin N, Fin (w i).length → Symbol)
    (fun p => listed p.2 (w p.1).point (w p.1).distinct (w p.1).positive)
    (fun p => c p.1 * coefficient p.1 p.2)
  refine hp.trans_eq ?_
  simp only [he, Fintype.sum_sigma, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun b' _ => ?_
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Primary
end
